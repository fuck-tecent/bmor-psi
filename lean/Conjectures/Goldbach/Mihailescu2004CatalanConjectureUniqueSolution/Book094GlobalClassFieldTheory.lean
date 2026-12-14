import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book090LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book091LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book092GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book093GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.DecompositionFields
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

theorem sUnitKummerKernelGenerator_mem_decompositionGroup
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    ((sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :
          (enlargedSUnitKummerRestrictionHom
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S).ker) :
        Gal(N/K)) ∈
      finitePlaceDecompositionGroup
        (K := K) (L := N)
        (sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  let sigmaKer :=
    sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigma : Gal(N/K) :=
    sigmaKer.1
  let P : Subgroup Gal(N/K) :=
    Subgroup.zpowers sigma
  let Ni := IntermediateField.fixedField P
  let : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG)
      S sigmaKer
  let : IsScalarTower K Ni N :=
    IntermediateField.isScalarTower_mid Ni
  let : IsMulCommutative Gal(N/K) :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S').1
  let q : HeightOneSpectrum (𝓞 Ni) :=
    sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let tau : N ≃ₐ[Ni] N :=
    IntermediateField.subgroupEquivAlgEquiv P
      ⟨sigma, Subgroup.mem_zpowers sigma⟩
  have hq :
      finitePlaceBelow (K := K) q =
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i :=
    sUnitKummerCoordinatePlace_below
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  have hfull :
      finitePlaceDecompositionGroup
          (K := Ni) (L := N) q =
        ⊤ :=
    sUnitKummerCoordinatePlace_decompositionGroup
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  have hmem :=
    restrictAutomorphismScalars_mem_finitePlaceDecompositionGroup_of_relative_eq_top
      (F := K) (M := Ni) (L := N)
      _ q hq hfull tau
  have htau :
      sigma =
        RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := Ni) tau := by
    apply AlgEquiv.ext
    intro x
    rfl
  change
    sigma ∈ finitePlaceDecompositionGroup
      (sUnitKummerChosenBasePlaces E n hmu p v hp hv hn r eG S i)
  rw [htau]
  exact hmem

theorem sUnitKummerChosenDecompositionGroup_eq_zpowers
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    finitePlaceDecompositionGroup
        (K := K) (L := N)
        (sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      Subgroup.zpowers
        ((sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i :
              (enlargedSUnitKummerRestrictionHom
                (K := K) (Omega := Omega) E n hmu
                (galois_pow_eq_one_of_equiv_pi_zmod
                  (K := K) E n r eG) S).ker) :
          Gal(N/K)) := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  let D :=
    finitePlaceDecompositionGroup
      (K := K) (L := N)
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  let sigmaKer :=
    sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigma : Gal(N/K) :=
    sigmaKer.1
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n
      (by
        exact_mod_cast n.ne_zero)
      hmu S'
  let : IsCyclic D :=
    finitePlaceDecompositionGroup_isCyclic_of_chosenUnramified
      (F := K) (L := N)
      _
      (sUnitKummerChosenBasePlace_isUnramified
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  have hsigma : sigma ∈ D :=
    sUnitKummerKernelGenerator_mem_decompositionGroup
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigmaD : D := ⟨sigma, hsigma⟩
  have horderD : orderOf sigmaD = (n : ℕ) := by
    calc
      orderOf sigmaD = orderOf sigma := by
        simpa only [sigmaD] using
          Subgroup.orderOf_mk sigma hsigma
      _ = orderOf sigmaKer := by
        simpa only [sigma] using
          Subgroup.orderOf_coe sigmaKer
      _ = (n : ℕ) :=
        orderOf_sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
  have hlower : (n : ℕ) ≤ Nat.card D := by
    rw [← horderD]
    exact orderOf_le_card
  let := Fintype.ofFinite D
  have hpow (g : D) : g ^ (n : ℕ) = 1 := by
    apply Subtype.ext
    exact
      fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S' g.1
  have hupper : Nat.card D ≤ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card D =
          (Finset.univ.filter
            (fun g : D => g ^ (n : ℕ) = 1)).card := by
        simp only [hpow, Finset.filter_true, Finset.card_univ]
      _ ≤ (n : ℕ) :=
        IsCyclic.card_pow_eq_one_le n.pos
  have hcard : Nat.card D = (n : ℕ) :=
    le_antisymm hupper hlower
  have hgen :
      Subgroup.zpowers sigmaD = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, horderD, hcard]
  calc
    D = (⊤ : Subgroup D).map D.subtype := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    _ = (Subgroup.zpowers sigmaD).map D.subtype := by
      rw [hgen]
    _ = Subgroup.zpowers sigma := by
      rw [MonoidHom.map_zpowers]
      congr 1

theorem finitePlaceSplitsCompletely_of_mem_sUnitKummerPrimeSet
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
    ∀ w,
      w ∈ sUnitKummerPrimeSet
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S →
        FinitePlaceSplitsCompletely
          (K := K) (L := E) w := by
  intro w hw
  rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
  obtain ⟨i, -, rfl⟩ := hw
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let _ : NumberField N :=
    NumberField.of_module_finite K N
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
  let : IsScalarTower K E N := by
    infer_instance
  apply
    finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
      (K := K) (E := E) (N := N)
  rw [
    sUnitKummerChosenDecompositionGroup_eq_zpowers
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]
  apply Subgroup.zpowers_le.mpr
  simpa only [enlargedSUnitKummerRestrictionHom, N, S'] using
    (sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i).property

theorem sUnitKummerChosenDecompositionField_eq_coordinateFixedField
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    IntermediateField.fixedField
        (finitePlaceDecompositionGroup
          (K := K) (L := N)
          (sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)) =
      sUnitKummerCoordinateFixedField
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  rw [
    sUnitKummerChosenDecompositionGroup_eq_zpowers
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]
  rfl

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtin
section
open scoped BigOperators Classical IsMulCommutative NumberField
  NumberField.LiesOver
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

noncomputable def globalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) :=
  infinitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) *
    finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L)

theorem globalArtinMonoidHom_continuous :
    Continuous
      (globalArtinMonoidHom
        (K := K) (L := L)) :=
  (infinitePlaceGlobalArtinMonoidHom_continuous
    (K := K) (L := L)).mul
      (finitePlaceGlobalArtinMonoidHom_continuous
        (K := K) (L := L))

theorem globalArtinMonoidHom_apply
    (a : IdeleGroup K) :
    globalArtinMonoidHom (K := K) (L := L) a =
      (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v a)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a) := by
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) a *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) a = _
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  rfl

@[simp]
theorem globalArtinMonoidHom_relativeIdeleNorm_eq_one
    (z : RelativeIdeleGroup K L) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (RelativeIdeleGroup.norm K L z) =
      1 := by
  rw [globalArtinMonoidHom_apply]
  have hnorm :
      RelativeIdeleGroup.norm K L z ∈
        (RelativeIdeleGroup.norm K L).range :=
    ⟨z, rfl⟩
  have hinfinite :
      (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (RelativeIdeleGroup.norm K L z))) =
        1 := by
    apply Finset.prod_eq_one
    intro v _
    apply MonoidHom.mem_ker.mp
    rw [chosenInfinitePlaceArtinMonoidHom_ker
      (K := K) (L := L) v]
    exact
      infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
          (K := K) (L := L)
          (RelativeIdeleGroup.norm K L z) hnorm v
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v
            (RelativeIdeleGroup.norm K L z))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    apply MonoidHom.mem_ker.mp
    rw [chosenFinitePlaceArtinMonoidHom_ker
      (K := K) (L := L) v]
    exact
      relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
          (K := K) (L := L) v z
  rw [hinfinite, hfinite, mul_one]

@[simp]
theorem globalArtinMonoidHom_ideleNorm_eq_one
    (a : IdeleGroup L) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K L a) =
      1 := by
  change
    globalArtinMonoidHom
        (K := K) (L := L)
        (RelativeIdeleGroup.norm K L
          ((relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L)).symm a)) =
      1
  exact
    globalArtinMonoidHom_relativeIdeleNorm_eq_one
      (K := K) (L := L)
      ((relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a)

theorem globalArtinMonoidHom_norm_eq_place_products
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : InfinitePlace M,
        W.1.LiesOver
      (infinitePlaceBelow (K := K) W).1 :=
      fun _ => ⟨rfl⟩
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
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      (∏ W : InfinitePlace M,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            (infinitePlaceBelow
              (K := K) W).Completion
            W.Completion
            (IdeleGroup.infiniteComponent W a))) *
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
  let : ∀ W : InfinitePlace M,
      W.1.LiesOver
        (infinitePlaceBelow (K := K) W).1 :=
    fun _ => ⟨rfl⟩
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
  change
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) *
      finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) = _
  rw [infinitePlaceGlobalArtinMonoidHom_norm_eq_prod,
    finitePlaceGlobalArtinMonoidHom_norm_eq_finprod]

omit [NumberField K] [NumberField L] in

theorem restrict_globalArtinMonoidHom_apply
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (a : IdeleGroup K') :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (globalArtinMonoidHom
          (K := K') (L := L') a) =
      (∏ v : InfinitePlace K',
        ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K))
          (chosenInfinitePlaceArtinMonoidHom
            (K := K') (L := L') v
            (IdeleGroup.infiniteComponent v a))) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K'),
        ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K))
          (chosenFinitePlaceArtinMonoidHom
            (K := K') (L := L') v
            (IdeleGroup.finiteComponent v a)) := by
  rw [globalArtinMonoidHom_apply, map_mul, map_prod]
  rw [MonoidHom.map_finprod
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K') (L := L') a)]

theorem globalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (globalArtinMonoidHom
          (K := K') (L := L')) =
      (globalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  change
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (infinitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a *
          finitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a)
  rw [map_mul]
  have hinfinite :
      ((AlgEquiv.restrictNormalHom L).comp
          (AlgEquiv.restrictScalarsHom K))
          (infinitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
        infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (infinitePlaceGlobalArtinMonoidHom_norm_restriction
          (K := K) (L := L))
        a
  have hfinite :
      ((AlgEquiv.restrictNormalHom L).comp
          (AlgEquiv.restrictScalarsHom K))
          (finitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (finitePlaceGlobalArtinMonoidHom_norm_restriction
          (K := K) (L := L))
        a
  rw [hinfinite, hfinite]

theorem globalArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsAbelianGalois K E] :
    (AlgEquiv.restrictNormalHom E).comp
        (globalArtinMonoidHom
          (K := K) (L := L)) =
      globalArtinMonoidHom
        (K := K) (L := E) := by
  apply MonoidHom.ext
  intro a
  change
    AlgEquiv.restrictNormalHom E
        (infinitePlaceGlobalArtinMonoidHom
            (K := K) (L := L) a *
          finitePlaceGlobalArtinMonoidHom
            (K := K) (L := L) a) =
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := E) a *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := E) a
  rw [map_mul]
  congr 1
  · simp only [infinitePlaceGlobalArtinMonoidHom,
      MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    exact DFunLike.congr_fun
      (chosenInfinitePlaceArtinMonoidHom_restrict_tower
        (K := K) (L := L) (E := E) v)
      (IdeleGroup.infiniteComponent v a)
  · change
      AlgEquiv.restrictNormalHom E
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.finiteComponent v a)) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := E) v
            (IdeleGroup.finiteComponent v a)
    rw [MonoidHom.map_finprod
      (AlgEquiv.restrictNormalHom E)
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := K) (L := L) a)]
    apply finprod_congr
    intro v
    exact DFunLike.congr_fun
      (chosenFinitePlaceArtinMonoidHom_restrict_tower
        (K := K) (L := L) (E := E) v)
      (IdeleGroup.finiteComponent v a)

@[simp]
theorem globalArtinMonoidHom_infinitePlaceIdele
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (infinitePlaceIdele v x) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  classical
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  have hinfinite :
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    unfold infinitePlaceGlobalArtinMonoidHom
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single v]
    · rw [MonoidHom.comp_apply,
        infinitePlaceIdele_infiniteComponent_same]
    · intro w _ hwv
      rw [MonoidHom.comp_apply,
        infinitePlaceIdele_infiniteComponent_of_ne v w x hwv,
        map_one]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  have hfinite :
      finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
        1 := by
    change
      (∏ᶠ w : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) w
          (IdeleGroup.finiteComponent w
            (infinitePlaceIdele v x))) = 1
    apply finprod_eq_one_of_forall_eq_one
    intro w
    rw [infinitePlaceIdele_finiteComponent, map_one]
  rw [hinfinite, hfinite, mul_one]

@[simp]
theorem globalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (finitePlaceIdele v x) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  rw [infinitePlaceGlobalArtinMonoidHom_finitePlaceIdele,
    finitePlaceGlobalArtinMonoidHom_finitePlaceIdele, one_mul]

theorem finitePlaceDecompositionGroup_le_globalArtinMonoidHom_range
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePlaceDecompositionGroup
        (K := K) (L := L) v ≤
      (globalArtinMonoidHom
        (K := K) (L := L)).range := by
  rw [← chosenFinitePlaceArtinMonoidHom_range
    (K := K) (L := L) v]
  intro σ hσ
  rcases hσ with ⟨x, rfl⟩
  exact
    ⟨finitePlaceIdele v x,
      globalArtinMonoidHom_finitePlaceIdele
        (K := K) (L := L) v x⟩

theorem globalArtinMonoidHom_surjective :
    Function.Surjective
      (globalArtinMonoidHom
        (K := K) (L := L)) := by
  let H : Subgroup (L ≃ₐ[K] L) :=
    (globalArtinMonoidHom
      (K := K) (L := L)).range
  let : H.Normal :=
    H.normal_of_isMulCommutative
  let E : IntermediateField K L :=
    IntermediateField.fixedField H
  let : IsGalois K E := by
    dsimp only [E]
    infer_instance
  have hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K),
        FinitePlaceSplitsCompletely
          (K := K) (L := E) v := by
    intro v
    apply
      finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
          (K := K) (E := E) (N := L) v
    rw [IntermediateField.restrictNormalHom_ker]
    change
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤
        (IntermediateField.fixedField H).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_fixedField]
    simpa only [H] using
      finitePlaceDecompositionGroup_le_globalArtinMonoidHom_range
        (K := K) (L := L) v
  have hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := E) v}.Finite := by
    apply Set.finite_empty.subset
    intro v hv
    exact
      (hv
        ((finitePlaceSplitsCompletely_iff_inExtension
          (K := K) (E := E) v).mp
            (hsplit v))).elim
  have hdegree :
      Module.finrank K E = 1 :=
    Cohomology.finrank_eq_one_of_finite_nonSplittingPlaces
      K E hfinite
  have hEbot :
      E = (⊥ : IntermediateField K L) :=
    IntermediateField.finrank_eq_one_iff.mp hdegree
  have hHtop :
      H = (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    calc
      H =
          (IntermediateField.fixedField H).fixingSubgroup :=
        (IntermediateField.fixingSubgroup_fixedField H).symm
      _ = E.fixingSubgroup := rfl
      _ = (⊥ : IntermediateField K L).fixingSubgroup :=
        congrArg
          (fun F : IntermediateField K L =>
            F.fixingSubgroup)
          hEbot
      _ = ⊤ := by
        rw [IntermediateField.fixingSubgroup_bot]
  apply MonoidHom.range_eq_top.mp
  simpa only [H] using hHtop

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.Conclusion
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

theorem
    sUnitLocalPowerKernel_sUnitKummerPrimeSet_eq_comap_sUnitFiniteKummerRadical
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
    sUnitLocalPowerKernel (K := K) n S' T =
      (sUnitFiniteKummerRadical
        (K := K) (L := E) n S').comap
          (SUnitGroup (K := K) S').subtype := by
  dsimp only
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
  let : IsScalarTower K E N := by
    infer_instance
  change
    sUnitLocalPowerKernel (K := K) n S' T =
      (sUnitFiniteKummerRadical
        (K := K) (L := E) n S').comap
          (SUnitGroup (K := K) S').subtype
  ext x
  constructor
  · intro hx
    have hxLocal :
        ∀ w : T,
          Units.map
                (algebraMap K
                  ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)).toMonoidHom
                (x : Kˣ) ∈
            (powMonoidHom (n : ℕ) :
              ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
                ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range :=
      (mem_sUnitLocalPowerKernel_iff
        (K := K) n S' T x).mp hx
    let aFull :
        (fullSUnitKummerSubgroup (K := K) n S').1 :=
      sUnitToFullSUnitKummerSubgroup
        (K := K) n S' x
    have haN :
        (x : Kˣ) ∈
          KummerTheory.finiteKummerRadicalSubgroup
            (K := K) (L := N) n :=
      KummerTheory.le_finiteKummerRadicalSubgroup_kummerRadicalExtension
        (K := K) (Omega := Omega) n hnK
        (fullSUnitKummerSubgroup (K := K) n S').1
        aFull.property
    obtain ⟨beta, hbeta⟩ :=
      (KummerTheory.mem_finiteKummerRadicalSubgroup_iff
        (K := K) (L := N) n).mp haN
    have hbetaCoordinate
        (i : Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S)) :
        (beta : N) ∈
          sUnitKummerCoordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i := by
      let wi :=
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
      have hwiT : wi ∈ T := by
        change
          wi ∈
            Finset.univ.image
              (sUnitKummerChosenBasePlaces
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S)
        exact
          Finset.mem_image.mpr
            ⟨i, Finset.mem_univ i, rfl⟩
      let wT : T := ⟨wi, hwiT⟩
      have hlocal :
              Units.map
                (algebraMap K (wi.adicCompletion K)).toMonoidHom
                (x : Kˣ) ∈
            (powMonoidHom (n : ℕ) :
              (wi.adicCompletion K)ˣ →*
                (wi.adicCompletion K)ˣ).range := by
        simpa [wT, wi] using hxLocal wT
      have hfixed :
          (beta : N) ∈
            IntermediateField.fixedField
              (HilbertRamification.absoluteValueDecompositionGroup K
                (chosenFinitePlaceExtension
                  (L := N) wi).1) :=
        (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
            (K := K) (L := N) wi n hmu (x : Kˣ) beta hbeta).mp
          hlocal
      rw [
        ← sUnitKummerChosenDecompositionField_eq_coordinateFixedField
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i]
      simpa only [finitePlaceDecompositionGroup] using hfixed
    let R :=
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S).ker
    let Fix : Subgroup R :=
      MulAction.stabilizer R (beta : N)
    have hgeneratorFix
        (i : Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S)) :
        sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i ∈
          Fix := by
      have hbi := hbetaCoordinate i
      change
        (beta : N) ∈
          IntermediateField.fixedField
            (Subgroup.zpowers
              ((sUnitKummerKernelGenerator
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i :
                    R).1)) at hbi
      rw [IntermediateField.mem_fixedField_iff] at hbi
      have hfix :=
        hbi
          ((sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i :
                R).1)
          (Subgroup.mem_zpowers
            ((sUnitKummerKernelGenerator
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i :
                  R).1))
      rw [show Fix = MulAction.stabilizer R (beta : N) from rfl,
        MulAction.mem_stabilizer_iff]
      simpa only [
        MulAction.subgroup_smul_def,
        AlgEquiv.smul_def] using hfix
    have hspan :
        (⨆ i :
            Fin
              (sUnitKummerPrimeCount
                (K := K) E n hmu r S),
          Subgroup.zpowers
            (sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i)) ≤
          Fix := by
      refine iSup_le ?_
      intro i
      exact Subgroup.zpowers_le.mpr (hgeneratorFix i)
    have hFixTop : Fix = ⊤ := by
      apply top_unique
      rw [
        ← iSup_zpowers_sUnitKummerKernelGenerator_eq_top
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S]
      exact hspan
    have hbetaKernel :
        (beta : N) ∈
          IntermediateField.fixedField
            (enlargedSUnitKummerRestrictionHom
              (K := K) (Omega := Omega) E n hmu
              (galois_pow_eq_one_of_equiv_pi_zmod
                (K := K) E n r eG) S).ker := by
      rw [IntermediateField.mem_fixedField_iff]
      intro sigma hsigma
      let sigmaR : R := ⟨sigma, hsigma⟩
      have hsigmaFix : sigmaR ∈ Fix := by
        rw [hFixTop]
        exact Subgroup.mem_top sigmaR
      have hfix :
          sigmaR • (beta : N) = (beta : N) := by
        exact
          MulAction.mem_stabilizer_iff.mp
            (show
              sigmaR ∈ MulAction.stabilizer R (beta : N) by
              simpa only [Fix] using hsigmaFix)
      simpa only [
        MulAction.subgroup_smul_def,
        AlgEquiv.smul_def] using hfix
    have hbetaEmbedded :
        (beta : N) ∈
          enlargedSUnitKummerEmbeddedExtension
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S := by
      rw [
        ← fixedField_enlargedSUnitKummerRestrictionHom_ker
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S]
      exact hbetaKernel
    change
      (beta : N) ∈ Set.range (algebraMap E N)
        at hbetaEmbedded
    obtain ⟨gamma, hgamma⟩ := hbetaEmbedded
    have hgamma_ne : gamma ≠ 0 := by
      intro hgammaZero
      apply beta.ne_zero
      calc
        (beta : N) = algebraMap E N gamma := hgamma.symm
        _ = 0 := by rw [hgammaZero, map_zero]
    let gammaUnit : Eˣ :=
      Units.mk0 gamma hgamma_ne
    change
      (x : Kˣ) ∈
        sUnitFiniteKummerRadical
          (K := K) (L := E) n S'
    apply
      (mem_sUnitFiniteKummerRadical_iff
        (K := K) (L := E) n S' (x : Kˣ)).mpr
    refine ⟨x.property, gammaUnit, ?_⟩
    apply Units.ext
    apply (algebraMap E N).injective
    change
      algebraMap E N (gamma ^ (n : ℕ)) =
        algebraMap E N
          (algebraMap K E ((x : Kˣ) : K))
    calc
      algebraMap E N (gamma ^ (n : ℕ)) =
          (beta : N) ^ (n : ℕ) := by
        rw [map_pow, hgamma]
      _ = algebraMap K N ((x : Kˣ) : K) := by
        simpa using congrArg Units.val hbeta
      _ =
          algebraMap E N
            (algebraMap K E ((x : Kˣ) : K)) := by
        rw [IsScalarTower.algebraMap_apply K E N]
  · intro hx
    change
      (x : Kˣ) ∈
        sUnitFiniteKummerRadical
          (K := K) (L := E) n S' at hx
    obtain ⟨_hxS, betaE, hbetaE⟩ :=
      (mem_sUnitFiniteKummerRadical_iff
        (K := K) (L := E) n S' (x : Kˣ)).mp hx
    let betaN : Nˣ :=
      Units.map (algebraMap E N).toMonoidHom betaE
    have hbetaN :
        betaN ^ (n : ℕ) =
          Units.map (algebraMap K N).toMonoidHom
            (x : Kˣ) := by
      calc
        betaN ^ (n : ℕ) =
            Units.map (algebraMap E N).toMonoidHom
              (betaE ^ (n : ℕ)) := by
          rw [map_pow]
        _ =
            Units.map (algebraMap E N).toMonoidHom
              (Units.map (algebraMap K E).toMonoidHom
                (x : Kˣ)) := by
          rw [hbetaE]
        _ =
            Units.map (algebraMap K N).toMonoidHom
              (x : Kˣ) := by
          apply Units.ext
          exact
            (IsScalarTower.algebraMap_apply
              K E N ((x : Kˣ) : K)).symm
    apply
      (mem_sUnitLocalPowerKernel_iff
        (K := K) n S' T x).mpr
    intro w
    have hw :
        (w : HeightOneSpectrum (𝓞 K)) ∈
          sUnitKummerPrimeSet
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S :=
      w.property
    rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
    obtain ⟨i, _hi, hwi⟩ := hw
    have hbetaEmbedded :
        (betaN : N) ∈
          enlargedSUnitKummerEmbeddedExtension
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S := by
      change
        (betaN : N) ∈ Set.range (algebraMap E N)
      exact ⟨(betaE : E), rfl⟩
    have hbetaCoordinate :
        (betaN : N) ∈
          sUnitKummerCoordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i := by
      exact
        enlargedSUnitKummerEmbeddedExtension_le_cyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S
          (sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)
          hbetaEmbedded
    have hbetaFixed :
        (betaN : N) ∈
          IntermediateField.fixedField
            (HilbertRamification.absoluteValueDecompositionGroup K
              (chosenFinitePlaceExtension
                (L := N)
                (sUnitKummerChosenBasePlaces
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i)).1) := by
      have hdecomp :
          (betaN : N) ∈
            IntermediateField.fixedField
              (finitePlaceDecompositionGroup
                (K := K) (L := N)
                (sUnitKummerChosenBasePlaces
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i)) := by
        rw [
          sUnitKummerChosenDecompositionField_eq_coordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i]
        exact hbetaCoordinate
      simpa only [finitePlaceDecompositionGroup] using hdecomp
    have hlocal :=
      (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
          (K := K) (L := N)
          (sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)
          n hmu (x : Kˣ) betaN hbetaN).mpr
        hbetaFixed
    rw [← hwi]
    exact hlocal

theorem supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      IdeleGroup.supportedAt (K := K) (S : Set _) ⊔
        IdeleGroup.principalSubgroup K = ⊤) :
    IdeleGroup.supportedAt
          (K := K)
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := L) n hmu S : Set _) ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  apply top_unique
  rw [← hS]
  apply sup_le
  · exact
      (IdeleGroup.supportedAt_mono
        (K := K)
        (show
          (S : Set (HeightOneSpectrum (𝓞 K))) ⊆
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := L) n hmu S : Set _) by
          intro v hv
          exact subset_enlargeByFiniteKummerRadicalSupport
            (K := K) (L := L) n hmu S hv)).trans le_sup_left
  · exact le_sup_right

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitLocalPowerMap
section
open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open KummerTheory
open LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

def sUnitLocalUnitPowerMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) :
    SUnitGroup (K := K) S →*
      ∀ v : T,
        (v.1.adicCompletionIntegers K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            (v.1.adicCompletionIntegers K)ˣ →*
              (v.1.adicCompletionIntegers K)ˣ).range :=
  MonoidHom.pi fun v =>
    let localPrincipal :
        SUnitGroup (K := K) S →* (v.1.adicCompletion K)ˣ :=
      ((IdeleGroup.finiteComponent v.1).comp
        (IdeleGroup.principalIdele K)).comp
          (SUnitGroup (K := K) S).subtype
    let localPrincipalUnit :
        SUnitGroup (K := K) S →*
          (v.1.adicCompletionIntegers K).units :=
      localPrincipal.codRestrict
        (v.1.adicCompletionIntegers K).units
        (fun x => by
          have hvS : v.1 ∉ S := by
            intro hvS
            exact (Finset.disjoint_left.mp hST) hvS v.2
          rw [
            HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
          change
            Valued.v
                (((IdeleGroup.finiteComponent v.1
                    (IdeleGroup.principalIdele K (x : Kˣ)) :
                      (v.1.adicCompletion K)ˣ) :
                  v.1.adicCompletion K)) =
              1
          rw [IdeleGroup.finiteComponent_principalIdele,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
          exact
            (mem_SUnitGroup_iff (K := K) S x).mp
              x.2 v.1 hvS)
    (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletionIntegers K)ˣ →*
            (v.1.adicCompletionIntegers K)ˣ).range).comp
      ((v.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.toMonoidHom.comp
        localPrincipalUnit)

theorem mem_powMonoidHom_range_adicCompletionIntegers_iff
    (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ+)
    (x : (v.adicCompletionIntegers K)ˣ) :
    x ∈ (powMonoidHom (n : ℕ) :
          (v.adicCompletionIntegers K)ˣ →*
            (v.adicCompletionIntegers K)ˣ).range ↔
      Units.map
          (algebraMap (v.adicCompletionIntegers K)
            (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletionIntegers K)ˣ)).mp hx
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine ⟨Units.map
      (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)).toMonoidHom y, ?_⟩
    rw [powMonoidHom_apply] at hy ⊢
    rw [← map_pow, hy]
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    have hxVal :
        Valued.v
            (((Units.map
              (algebraMap (v.adicCompletionIntegers K)
                (v.adicCompletion K)).toMonoidHom x :
                  (v.adicCompletion K)ˣ) :
                v.adicCompletion K)) =
          1 :=
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
        (K := K) (v := v)).mp x.isUnit
    have hyValPow :
        Valued.v (((y ^ (n : ℕ) : (v.adicCompletion K)ˣ) :
          v.adicCompletion K)) = 1 := by
      rw [hy]
      exact hxVal
    have hyValPow' :
        Valued.v ((y : (v.adicCompletion K)ˣ) :
            v.adicCompletion K) ^ (n : ℕ) = 1 := by
      rw [Units.val_pow_eq_pow_val] at hyValPow
      rw [map_pow] at hyValPow
      exact hyValPow
    have hyVal :
        Valued.v ((y : (v.adicCompletion K)ˣ) :
            v.adicCompletion K) = 1 :=
      (pow_left_injective
        (M := WithZero (Multiplicative ℤ))
        (n := (n : ℕ)) n.ne_zero)
          (by simpa only [one_pow] using hyValPow')
    let yO : v.adicCompletionIntegers K :=
      ⟨(y : v.adicCompletion K), hyVal.le⟩
    have hyOUnit : IsUnit yO :=
      Valuation.Integers.isUnit_of_one'
        (HeightOneSpectrum.adicCompletionIntegers.integers K v) (by
          change
            Valued.v ((y : (v.adicCompletion K)ˣ) :
              v.adicCompletion K) = 1
          exact hyVal)
    obtain ⟨z, hz⟩ := hyOUnit
    have hzField :
        Units.map
            (algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K)).toMonoidHom z =
          y := by
      apply Units.ext
      change ((z : v.adicCompletionIntegers K) :
        v.adicCompletion K) = (y : v.adicCompletion K)
      rw [hz]
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletionIntegers K)ˣ)).mpr
    refine ⟨z, ?_⟩
    rw [powMonoidHom_apply]
    apply Units.map_injective
      (f := (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)).toMonoidHom)
      (FaithfulSMul.algebraMap_injective
        (v.adicCompletionIntegers K)
        (v.adicCompletion K))
    rw [map_pow, hzField, hy]

theorem sUnitLocalUnitPowerMap_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) :
    (sUnitLocalUnitPowerMap (K := K) n S T hST).ker =
      sUnitLocalPowerKernel (K := K) n S T := by
  ext x
  let localUnit (v : T) :
      (v.1.adicCompletionIntegers K)ˣ :=
    (v.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
      ⟨IdeleGroup.finiteComponent v.1
          (IdeleGroup.principalIdele K (x : Kˣ)), by
        have hvS : v.1 ∉ S := by
          intro hvS
          exact (Finset.disjoint_left.mp hST) hvS v.2
        rw [
          HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
        rw [IdeleGroup.finiteComponent_principalIdele,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact
          (mem_SUnitGroup_iff (K := K) S x).mp
            x.2 v.1 hvS⟩
  have localUnit_toField (v : T) :
      Units.map
          (algebraMap (v.1.adicCompletionIntegers K)
            (v.1.adicCompletion K)).toMonoidHom (localUnit v) =
        Units.map
          (algebraMap K (v.1.adicCompletion K)).toMonoidHom
          (x : Kˣ) := by
    apply Units.ext
    rfl
  rw [mem_sUnitLocalPowerKernel_iff, MonoidHom.mem_ker]
  constructor
  · intro hx v
    have hv := congrFun hx v
    rw [Pi.one_apply] at hv
    change QuotientGroup.mk' _ (localUnit v) = 1 at hv
    have hvInteger :=
      (QuotientGroup.eq_one_iff (localUnit v)).mp hv
    have hvField :=
      (mem_powMonoidHom_range_adicCompletionIntegers_iff
        v.1 n (localUnit v)).mp hvInteger
    rw [localUnit_toField v] at hvField
    exact hvField
  · intro hx
    funext v
    rw [Pi.one_apply]
    change QuotientGroup.mk' _ (localUnit v) = 1
    apply (QuotientGroup.eq_one_iff (localUnit v)).mpr
    apply
      (mem_powMonoidHom_range_adicCompletionIntegers_iff
        v.1 n (localUnit v)).mpr
    rw [localUnit_toField v]
    exact hx v

theorem sUnitLocalUnitPowerMap_sUnitKummerPrimeSet_surjective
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
    let hST : Disjoint S' T :=
      (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S).symm
    Function.Surjective
      (sUnitLocalUnitPowerMap (K := K) n S' T hST) := by
  classical
  dsimp only
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S).symm
  let LocalPowerTarget : Type :=
    ∀ w : T,
      (w.1.adicCompletionIntegers K)ˣ ⧸
        (powMonoidHom (n : ℕ) :
          (w.1.adicCompletionIntegers K)ˣ →*
            (w.1.adicCompletionIntegers K)ˣ).range
  let f : SUnitGroup (K := K) S' →* LocalPowerTarget :=
    sUnitLocalUnitPowerMap (K := K) n S' T hST
  let rangeF : Subgroup LocalPowerTarget :=
    MonoidHom.range
      (G := SUnitGroup (K := K) S') (N := LocalPowerTarget) f
  let SU : Subgroup Kˣ :=
    SUnitGroup (K := K) S'
  let Delta : Subgroup SU :=
    sUnitLocalPowerKernel (K := K) n S' T
  let P : Subgroup SU :=
    (powMonoidHom (n : ℕ) : SU →* SU).range
  let H : Subgroup Kˣ :=
    sUnitFiniteKummerRadical
      (K := K) (L := E) n S'
  let Npow : Subgroup Kˣ :=
    KummerTheory.unitNthPowersSubgroup K n
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := E) n
  change Function.Surjective f
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hDeltaEq :
      Delta = H.subgroupOf SU := by
    change
      sUnitLocalPowerKernel (K := K) n S' T =
        (sUnitFiniteKummerRadical
          (K := K) (L := E) n S').comap
            (SUnitGroup (K := K) S').subtype
    exact
      sUnitLocalPowerKernel_sUnitKummerPrimeSet_eq_comap_sUnitFiniteKummerRadical
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
  have hP :
      P = Npow.subgroupOf SU := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ :=
        (MonoidHom.mem_range
          (G := SU)).mp hx
      rw [powMonoidHom_apply] at hy
      change (x : Kˣ) ∈ Npow
      apply
        (KummerTheory.mem_unitNthPowersSubgroup_iff n).mpr
      refine ⟨(y : Kˣ), ?_⟩
      exact congrArg (fun z : SU => (z : Kˣ)) hy
    · intro hx
      change (x : Kˣ) ∈ Npow at hx
      obtain ⟨y, hy⟩ :=
        (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hx
      have hySU : y ∈ SU :=
        mem_sUnitGroup_of_pow_mem
          (K := K) S' n y (by
            rw [hy]
            exact x.property)
      let ySU : SU := ⟨y, hySU⟩
      apply
        (MonoidHom.mem_range
          (G := SU)).mpr
      refine ⟨ySU, ?_⟩
      rw [powMonoidHom_apply]
      apply Subtype.ext
      exact hy
  have hHle : H ≤ SU := by
    exact inf_le_left
  have hsup :
      H ⊔ Npow = D.carrier := by
    change
      (sUnitKummerSubgroup
        (K := K) (L := E) n S').1 =
          KummerTheory.finiteKummerRadicalSubgroup
            (K := K) (L := E) n
    exact
      enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
        (K := K) (L := E) n hmu S
  let eDelta :
      Delta ⧸ P.subgroupOf Delta ≃*
        H.subgroupOf SU ⧸
          P.subgroupOf (H.subgroupOf SU) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      rfl hDeltaEq
  let ePower :
      H.subgroupOf SU ⧸
          P.subgroupOf (H.subgroupOf SU) ≃*
        H.subgroupOf SU ⧸
          (Npow.subgroupOf SU).subgroupOf
            (H.subgroupOf SU) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      hP rfl
  let eH :
      H.subgroupOf SU ≃* H :=
    Subgroup.subgroupOfEquivOfLe hHle
  have hmap :
      ((Npow.subgroupOf SU).subgroupOf
          (H.subgroupOf SU)).map eH =
        Npow.subgroupOf H := by
    rw [Subgroup.map_equiv_eq_comap_symm]
    rfl
  let eInside :
      H.subgroupOf SU ⧸
          (Npow.subgroupOf SU).subgroupOf
            (H.subgroupOf SU) ≃*
        H ⧸ Npow.subgroupOf H :=
    QuotientGroup.congr _ _ eH hmap
  let eSecond :
      H ⧸ Npow.subgroupOf H ≃*
        (H ⊔ Npow : Subgroup Kˣ) ⧸
          Npow.subgroupOf (H ⊔ Npow) :=
    QuotientGroup.quotientInfEquivProdNormalQuotient
      H Npow
  let eRadicalCarrier :
      (H ⊔ Npow : Subgroup Kˣ) ⧸
          Npow.subgroupOf (H ⊔ Npow) ≃*
        D.carrier ⧸ Npow.subgroupOf D.carrier :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      rfl hsup
  have hden :
      Npow.subgroupOf D.carrier =
        D.ambientNthPowersSubgroup := by
    rfl
  let eNamedRadical :
      D.carrier ⧸ Npow.subgroupOf D.carrier ≃*
        D.RadicalQuotient :=
    (QuotientGroup.quotientMulEquivOfEq hden).trans
      D.radicalQuotientMulEquiv.symm
  let : CommGroup Gal(E/K) := by
    infer_instance
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod
      (K := K) E n r eG
  let hbase :
      KummerTheory.NthRootsOfUnityInBase
        (K := K) (L := E) n :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := E) n hmu
  let eKummer :
      D.RadicalQuotient ≃*
        (Gal(E/K) →*
          KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.finiteKummerCharacterEquiv
      n hbase
  let eDual :
      (Gal(E/K) →*
          KummerTheory.nthRootsSubgroup E (n : ℕ)) ≃*
        Gal(E/K) :=
    Classical.choice <|
      KummerTheory.finiteNthRootsCharacterDuality
        (G := Gal(E/K)) (K := K) (L := E)
        n hmu hexponentE
  let eQuotient :
      Delta ⧸ P.subgroupOf Delta ≃*
        Gal(E/K) :=
    eDelta.trans
      (ePower.trans
        (eInside.trans
          (eSecond.trans
            (eRadicalCarrier.trans
              (eNamedRadical.trans
                (eKummer.trans eDual))))))
  have hDeltaCard :
      Nat.card
          (Delta ⧸
            sUnitLocalPowerKernelNthPowers
              (K := K) n S' T) =
        (n : ℕ) ^ r := by
    change
      Nat.card (Delta ⧸ P.subgroupOf Delta) =
        (n : ℕ) ^ r
    calc
      Nat.card (Delta ⧸ P.subgroupOf Delta) =
          Nat.card Gal(E/K) :=
        Nat.card_congr eQuotient.toEquiv
      _ = (n : ℕ) ^ r := by
        rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
        simp
  have hPLe : P ≤ Delta :=
    nthPowerSubgroup_le_sUnitLocalPowerKernel
      (K := K) n S' T
  have hRel :
      P.relIndex Delta = (n : ℕ) ^ r := by
    change
      Nat.card
          (Delta ⧸
            sUnitLocalPowerKernelNthPowers
              (K := K) n S' T) =
        (n : ℕ) ^ r
    exact hDeltaCard
  have hPIndex :
      P.index =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    change
      Nat.card
          (SUnitGroup (K := K) S' ⧸
            (powMonoidHom (n : ℕ) :
              SUnitGroup (K := K) S' →*
                SUnitGroup (K := K) S').range) =
        (n : ℕ) ^ totalPlaceCard (K := K) S'
    exact
      card_sUnit_nthPowerQuotient
        (K := K) S' n hmu
  have hIndexFactor :
      (n : ℕ) ^ r * Delta.index =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    rw [← hRel, ← hPIndex]
    exact Subgroup.relIndex_mul_index hPLe
  have hr :
      r ≤ totalPlaceCard (K := K) S' :=
    galoisRank_le_totalPlaceCard_enlargedS
      (K := K) (Omega := Omega) E n hnOne hmu
      r eG S
  have hsplit :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hDeltaIndex :
      Delta.index =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    have hcancel :
        (n : ℕ) ^ r * Delta.index =
          (n : ℕ) ^ r *
            (n : ℕ) ^
              (totalPlaceCard (K := K) S' - r) :=
      hIndexFactor.trans hsplit
    exact
      Nat.eq_of_mul_eq_mul_left
        (pow_pos n.pos r) hcancel
  have hfker :
      f.ker = Delta := by
    change
      (sUnitLocalUnitPowerMap
        (K := K) n S' T hST).ker =
          sUnitLocalPowerKernel (K := K) n S' T
    exact
      sUnitLocalUnitPowerMap_ker
        (K := K) n S' T hST
  have hRangeCard :
      Nat.card rangeF =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    rw [← Subgroup.index_ker
      (G := SUnitGroup (K := K) S') (G' := LocalPowerTarget) f, hfker]
    exact hDeltaIndex
  have hLocalCard
      (w : T) :
      Nat.card
          ((w.1.adicCompletionIntegers K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletionIntegers K)ˣ →*
                (w.1.adicCompletionIntegers K)ˣ).range) =
        (n : ℕ) := by
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        (Valued.v :
          Valuation (w.1.adicCompletion K)
            (WithZero (Multiplicative ℤ)))
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    have hnu : Function.Surjective
        (Valued.v :
          Valuation (w.1.adicCompletion K)
            (WithZero (Multiplicative ℤ))) :=
      w.1.valuedAdicCompletion_surjective K
    have hw :
        w.1 ∈
          sUnitKummerPrimeSet
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S :=
      w.2
    rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
    obtain ⟨i, _hi, hi⟩ := hw
    have hnGlobal :
        w.1.valuation K ((n : ℕ) : K) = 1 := by
      rw [← hi]
      exact
        sUnitKummerChosenBasePlaces_valuation_natCast_eq_one
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
    have hnatCast :
        (((n : ℕ) : K) : w.1.adicCompletion K) =
          ((n : ℕ) : w.1.adicCompletion K) := by
      change
        algebraMap K (w.1.adicCompletion K) ((n : ℕ) : K) =
          ((n : ℕ) : w.1.adicCompletion K)
      rw [map_natCast]
    have hnuN :
        Valued.v ((n : ℕ) : w.1.adicCompletion K) = 1 := by
      rw [← hnatCast,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact hnGlobal
    have hnuNF :
        F.valuation ((n : ℕ) : w.1.adicCompletion K) = 1 := by
      dsimp only [F]
      unfold
        LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      unfold
        LocalFieldTheory.DiscreteValuationField.LocalField.coherentWithZeroMultiplicativeIntGroup
      exact hnuN
    have hpnd :
        ¬ F.residueCharacteristic ∣ (n : ℕ) := by
      rw [←
        F.valuation_natCast_lt_one_iff_residueCharacteristic_dvd]
      rw [hnuNF]
      exact lt_irrefl 1
    let :
        Fact
          (Nat.Coprime (n : ℕ)
            F.residueCharacteristic) :=
      ⟨(F.residueCharacteristic_prime.coprime_iff_not_dvd.mpr
        hpnd).symm⟩
    let eValuationSubringUnits :
        F.valuationSubringˣ ≃*
          (w.1.adicCompletionIntegers K)ˣ := by
      exact MulEquiv.refl ((w.1.adicCompletionIntegers K)ˣ)
    have hindexPackaged :
        Nat.card
            (F.valuationSubringˣ ⧸
              (powMonoidHom (n : ℕ) :
                F.valuationSubringˣ →* F.valuationSubringˣ).range) =
          Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) := by
      simpa only [F] using
        LocalFieldTheory.DiscreteValuationField.LocalField.mixed_unitIndex_of_coprime
          (Valued.v :
            Valuation (w.1.adicCompletion K)
              (WithZero (Multiplicative ℤ)))
          hnu (n := (n : ℕ))
    have hindex :
        Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
          Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) := by
      calc
        Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
            Nat.card
              (F.valuationSubringˣ ⧸
                (powMonoidHom (n : ℕ) :
                  F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
          exact Nat.card_congr
            (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
              (w.1.adicCompletionIntegers K)ˣ
              F.valuationSubringˣ
              (n : ℕ)
              eValuationSubringUnits.symm).toEquiv
        _ = Nat.card
              ((powMonoidHom (n : ℕ) :
                (w.1.adicCompletion K)ˣ →*
                  (w.1.adicCompletion K)ˣ).ker) :=
          hindexPackaged
    have hroots :
        Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) =
          (n : ℕ) := by
      rw [
        LocalFieldTheory.powMonoidHom_ker_units_eq_rootsOfUnity]
      obtain ⟨zeta, hzeta⟩ := hmu
      have hzetaPrimitive :
          IsPrimitiveRoot zeta (n : ℕ) :=
        (mem_primitiveRoots n.pos).mp hzeta
      exact
        (hzetaPrimitive.map_of_injective
          (algebraMap K
            (w.1.adicCompletion K)).injective).card_rootsOfUnity
    simpa only [hroots] using hindex
  have hTcard :
      T.card =
        sUnitKummerPrimeCount
          (K := K) E n hmu r S :=
    sUnitKummerPrimeSet_card
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  have hTargetCard :
      Nat.card
          (∀ w : T,
            (w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    rw [Nat.card_pi]
    calc
      (∏ w : T,
          Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range)) =
          ∏ _w : T, (n : ℕ) := by
        apply Finset.prod_congr rfl
        intro w _
        exact hLocalCard w
      _ = (n : ℕ) ^ T.card := by
        simp
      _ =
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
        rw [hTcard]
        rfl
  let : Finite rangeF :=
    Nat.finite_of_card_ne_zero (by
      rw [hRangeCard]
      exact pow_ne_zero _ n.ne_zero)
  have hRangeTop :
      rangeF = ⊤ :=
    Subgroup.eq_top_of_card_eq rangeF
      (hRangeCard.trans hTargetCard.symm)
  exact
    (MonoidHom.range_eq_top
      (G := SUnitGroup (K := K) S') (N := LocalPowerTarget) (f := f)).mp hRangeTop

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.ExtensionBehavior
section
open scoped BigOperators Classical NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

omit [NumberField L] in
private theorem infinitePlaceCompletionMap_isometry
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.1.LiesOver v₀.1] :
    Isometry
      (AbsoluteValue.Completion.map v₀.1 W.1) := by
  exact AbsoluteValue.Completion.isometry_map v₀.1 W.1

omit [NumberField L] in

private theorem nnnormUnitHom_infinitePlaceCompletionMap
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.1.LiesOver v₀.1]
    (x : v₀.Completionˣ) :
    nnnormUnitHom W.Completion
        (Units.map
          (AbsoluteValue.Completion.map v₀.1 W.1) x) =
      nnnormUnitHom v₀.Completion x := by
  apply Units.ext
  change
    ‖AbsoluteValue.Completion.map v₀.1 W.1 (x : v₀.Completion)‖₊ =
      ‖(x : v₀.Completion)‖₊
  apply NNReal.eq
  exact
    (infinitePlaceCompletionMap_isometry
      (K := K) (L := L) v₀ W).norm_map_of_map_zero
      (map_zero
        (AbsoluteValue.Completion.map v₀.1 W.1))
      (x : v₀.Completion)

private noncomputable def infinitePlaceFiberEquivPlacesOver
    (v₀ : InfinitePlace K) :
    {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v₀} ≃
      {W : InfinitePlace L // W ∈ v₀.placesOver L} where
  toFun W :=
    ⟨W.1, ⟨congrArg (fun v : InfinitePlace K => v.1) W.2⟩⟩
  invFun W :=
    ⟨W.1, by
      change W.1.comap (algebraMap K L) = v₀
      let : W.1.1.LiesOver v₀.1 := W.2
      exact InfinitePlace.LiesOver.comap_eq W.1 v₀⟩
  left_inv W := Subtype.ext rfl
  right_inv W := Subtype.ext rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

private theorem infinitePlace_mult_eq_base_mult_mul_inertiaDeg
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L) :
    W.mult = v₀.mult * v₀.inertiaDeg W := by
  let : W.1.LiesOver v₀.1 := hW
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · have hUnramified : W.IsUnramified K :=
        InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)
      rw [InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_one
          ⟨hW, hUnramified⟩]
    · have hComapReal :
          (W.comap (algebraMap K L)).IsReal := by
        rw [InfinitePlace.LiesOver.comap_eq W v₀]
        exact hvReal
      have hRamified : W.IsRamified K :=
        InfinitePlace.isRamified_iff.mpr
          ⟨hWComplex, hComapReal⟩
      rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_two
          ⟨hW, hRamified⟩]
  · have hWComplex :
        W.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under
        W hvComplex
    have hComapComplex :
        (W.comap (algebraMap K L)).IsComplex := by
      rw [InfinitePlace.LiesOver.comap_eq W v₀]
      exact hvComplex
    have hUnramified : W.IsUnramified K :=
      InfinitePlace.isUnramified_iff.mpr
        (Or.inr hComapComplex)
    rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
      InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
      InfinitePlace.inertiaDeg_eq_one
        ⟨hW, hUnramified⟩]

omit [FiniteDimensional K L] in

private theorem infinitePlaceFiber_inertiaDeg_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀},
      v₀.inertiaDeg W.1 =
        Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v₀},
        v₀.inertiaDeg W.1) =
        ∑ W : {W : InfinitePlace L //
            W ∈ v₀.placesOver L},
          v₀.inertiaDeg W.1 :=
      Fintype.sum_equiv
        (infinitePlaceFiberEquivPlacesOver
          (K := K) (L := L) v₀)
        (fun W => v₀.inertiaDeg W.1)
        (fun W => v₀.inertiaDeg W.1)
        (fun _ => rfl)
    _ =
        ∑ W ∈ v₀.placesOver L,
          v₀.inertiaDeg W := by
      symm
      apply Finset.sum_subtype
      intro W
      simp
    _ = Module.finrank K L := by
      exact
        InfinitePlace.sum_inertiaDeg_eq_finrank
          K L v₀

omit [FiniteDimensional K L] in

private theorem infinitePlaceFiber_mult_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀},
      W.1.mult =
        v₀.mult * Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v₀},
        W.1.mult) =
        ∑ W : {W : InfinitePlace L //
            infinitePlaceBelow (K := K) W = v₀},
          v₀.mult * v₀.inertiaDeg W.1 := by
      apply Finset.sum_congr rfl
      intro W _
      exact
        infinitePlace_mult_eq_base_mult_mul_inertiaDeg
          (K := K) (L := L) v₀ W.1
          ⟨congrArg (fun v : InfinitePlace K => v.1) W.2⟩
    _ =
        v₀.mult *
          ∑ W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀},
            v₀.inertiaDeg W.1 := by
      rw [Finset.mul_sum]
    _ = v₀.mult * Module.finrank K L := by
      rw [infinitePlaceFiber_inertiaDeg_sum
        (K := K) (L := L) v₀]

theorem archimedeanNorm_extension
    (a : IdeleGroup K) :
    InfiniteIdeleGroup.archimedeanNorm
        (extension K L a).1 =
      InfiniteIdeleGroup.archimedeanNorm a.1 ^
        Module.finrank K L := by
  classical
  have hlocal (W : InfinitePlace L) :
      nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) =
        nnnormUnitHom
          (infinitePlaceBelow (K := K) W).Completion
          (infiniteComponent
            (infinitePlaceBelow (K := K) W) a) := by
    let v₀ := infinitePlaceBelow (K := K) W
    let : W.1.LiesOver v₀.1 := ⟨rfl⟩
    rw [extension_infiniteComponent K L a W]
    exact
      nnnormUnitHom_infinitePlaceCompletionMap
        (K := K) (L := L) v₀ W
        (infiniteComponent v₀ a)
  rw [InfiniteIdeleGroup.archimedeanNorm_apply,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  change
    (∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) ^ W.mult) =
      (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
        Module.finrank K L
  simp_rw [hlocal]
  calc
    (∏ W : InfinitePlace L,
        nnnormUnitHom
            (infinitePlaceBelow (K := K) W).Completion
            (infiniteComponent
              (infinitePlaceBelow (K := K) W) a) ^
          W.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom
                (infinitePlaceBelow
                  (K := K) W.1).Completion
                (infiniteComponent
                  (infinitePlaceBelow
                    (K := K) W.1) a) ^
              W.1.mult :=
      (Fintype.prod_fiberwise
        (infinitePlaceBelow (K := K))
        (fun W : InfinitePlace L =>
          nnnormUnitHom
              (infinitePlaceBelow (K := K) W).Completion
              (infiniteComponent
                (infinitePlaceBelow (K := K) W) a) ^
            W.mult)).symm
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (infiniteComponent v₀ a) ^
              W.1.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      rw [W.2]
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (∑ W : {W : InfinitePlace L //
                infinitePlaceBelow (K := K) W = v₀},
              W.1.mult) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      exact
        Finset.prod_pow_eq_pow_sum
          Finset.univ
          (fun W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀} =>
            W.1.mult)
          (nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a))
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (v₀.mult * Module.finrank K L) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infinitePlaceFiber_mult_sum
        (K := K) (L := L) v₀]
    _ =
        ∏ v₀ : InfinitePlace K,
          (nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult) ^
            Module.finrank K L := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [pow_mul]
    _ =
        (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
          Module.finrank K L := by
      exact
        Finset.prod_pow
          Finset.univ
          (Module.finrank K L)
          (fun v₀ : InfinitePlace K =>
            nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult)

theorem absoluteNorm_extension
    (a : IdeleGroup K) :
    absoluteNorm (extension K L a) =
      absoluteNorm a ^ Module.finrank K L := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_extension,
    archimedeanNorm_extension]
  calc
    FiniteIdeleGroup.absoluteNorm a.2 ^ Module.finrank K L *
          (InfiniteIdeleGroup.archimedeanNorm a.1 ^
            Module.finrank K L)⁻¹ =
        FiniteIdeleGroup.absoluteNorm a.2 ^ Module.finrank K L *
          (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹ ^
            Module.finrank K L := by
      rw [inv_pow]
    _ =
        (FiniteIdeleGroup.absoluteNorm a.2 *
          (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹) ^
            Module.finrank K L := by
      rw [mul_pow]

theorem absoluteNorm_relativeIdeleBaseChange_inclusion_of_finite_eq_one
    (a : IdeleGroup ℚ)
    (ha : a.2 = 1) :
    absoluteNorm
        (relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := L)
          (RelativeIdeleGroup.inclusion ℚ L a)) =
      absoluteNorm a ^ Module.finrank ℚ L := by
  change
    absoluteNorm (extension ℚ L a) =
      absoluteNorm a ^ Module.finrank ℚ L
  have hfinite : (extension ℚ L a).2 = 1 := by
    apply RestrictedProduct.ext
    intro W
    change finiteComponent W (extension ℚ L a) = 1
    rw [extension_finiteComponent]
    change
      Units.map
          (finitePlaceAdicCompletionMap ℚ L
            (finitePlaceBelow (K := ℚ) W)
            ⟨W, rfl⟩).toMonoidHom
          (a.2 (finitePlaceBelow (K := ℚ) W)) =
        1
    rw [ha]
    exact map_one _
  rw [absoluteNorm_apply, absoluteNorm_apply, hfinite, ha,
    map_one, one_mul,
    archimedeanNorm_extension (K := ℚ) (L := L)]
  simpa only [map_one, one_mul] using
    (inv_pow (InfiniteIdeleGroup.archimedeanNorm a.1)
      (Module.finrank ℚ L)).symm

end IdeleGroup

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeDegreeSubextension
section
noncomputable section

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]


noncomputable def cyclicGaloisGenerator : (L ≃ₐ[K] L) :=
  (IsCyclic.exists_generator (α := (L ≃ₐ[K] L))).choose

omit [FiniteDimensional K L] [IsGalois K L] in
theorem mem_zpowers_cyclicGaloisGenerator (σ : (L ≃ₐ[K] L)) :
    σ ∈ Subgroup.zpowers
      (cyclicGaloisGenerator (K := K) (L := L)) :=
  (IsCyclic.exists_generator (α := (L ≃ₐ[K] L))).choose_spec σ

theorem orderOf_cyclicGaloisGenerator :
    orderOf (cyclicGaloisGenerator (K := K) (L := L)) =
      Module.finrank K L := by
  rw [orderOf_eq_card_of_forall_mem_zpowers
    (mem_zpowers_cyclicGaloisGenerator (K := K) (L := L))]
  exact IsGalois.card_aut_eq_finrank K L

noncomputable def cyclicDegreePrime
    (hdegree : 1 < Module.finrank K L) : ℕ :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose

omit [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] in
theorem cyclicDegreePrime_prime
    (hdegree : 1 < Module.finrank K L) :
    (cyclicDegreePrime (K := K) (L := L) hdegree).Prime :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose_spec.1

omit [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] in
theorem cyclicDegreePrime_dvd_finrank
    (hdegree : 1 < Module.finrank K L) :
    cyclicDegreePrime (K := K) (L := L) hdegree ∣
      Module.finrank K L :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose_spec.2

noncomputable def cyclicPrimeDegreeSubgroup
    (hdegree : 1 < Module.finrank K L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.zpowers
    ((cyclicGaloisGenerator (K := K) (L := L)) ^
      cyclicDegreePrime (K := K) (L := L) hdegree)

theorem cyclicPrimeDegreeSubgroup_card
    (hdegree : 1 < Module.finrank K L) :
    Nat.card
        (cyclicPrimeDegreeSubgroup
          (K := K) (L := L) hdegree) =
      Module.finrank K L /
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  rw [cyclicPrimeDegreeSubgroup, Nat.card_zpowers,
    orderOf_pow_of_dvd
      (cyclicDegreePrime_prime
        (K := K) (L := L) hdegree).ne_zero
      (by
        rw [orderOf_cyclicGaloisGenerator]
        exact cyclicDegreePrime_dvd_finrank
          (K := K) (L := L) hdegree),
    orderOf_cyclicGaloisGenerator]

theorem cyclicPrimeDegreeSubgroup_index
    (hdegree : 1 < Module.finrank K L) :
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree).index =
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let p :=
    cyclicDegreePrime (K := K) (L := L) hdegree
  have hp : p.Prime :=
    cyclicDegreePrime_prime
      (K := K) (L := L) hdegree
  have hpDvd : p ∣ Module.finrank K L :=
    cyclicDegreePrime_dvd_finrank
      (K := K) (L := L) hdegree
  have hcardP :
      Nat.card P = Module.finrank K L / p :=
    cyclicPrimeDegreeSubgroup_card
      (K := K) (L := L) hdegree
  have hcardG :
      Nat.card (L ≃ₐ[K] L) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank K L
  have hmul :
      (Module.finrank K L / p) * P.index =
        Module.finrank K L := by
    simpa only [hcardP, ← Nat.card_eq_fintype_card, hcardG] using
      P.card_mul_index
  have hdivpos :
      0 < Module.finrank K L / p :=
    Nat.div_pos
      (Nat.le_of_dvd Module.finrank_pos hpDvd)
      hp.pos
  apply Nat.mul_left_cancel hdivpos
  calc
    (Module.finrank K L / p) * P.index =
        Module.finrank K L := hmul
    _ = (Module.finrank K L / p) * p :=
      (Nat.div_mul_cancel hpDvd).symm

noncomputable instance cyclicPrimeDegreeSubgroup_normal
    (hdegree : 1 < Module.finrank K L) :
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree).Normal :=
  inferInstance

noncomputable def cyclicPrimeDegreeIntermediate
    (hdegree : 1 < Module.finrank K L) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree)

noncomputable instance cyclicPrimeDegreeIntermediate_isGalois
    (hdegree : 1 < Module.finrank K L) :
    IsGalois K
      (cyclicPrimeDegreeIntermediate
        (K := K) (L := L) hdegree) := by
  unfold cyclicPrimeDegreeIntermediate
  infer_instance

theorem cyclicPrimeDegreeIntermediate_finrank
    (hdegree : 1 < Module.finrank K L) :
    Module.finrank K
        (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree) =
      cyclicDegreePrime (K := K) (L := L) hdegree := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let M :=
    cyclicPrimeDegreeIntermediate
      (K := K) (L := L) hdegree
  let : P.Normal :=
    cyclicPrimeDegreeSubgroup_normal
      (K := K) (L := L) hdegree
  let : IsGalois K M :=
    cyclicPrimeDegreeIntermediate_isGalois
      (K := K) (L := L) hdegree
  calc
    Module.finrank K M =
        Nat.card (M ≃ₐ[K] M) :=
      (IsGalois.card_aut_eq_finrank K M).symm
    _ = Nat.card ((L ≃ₐ[K] L) ⧸ P) :=
      Nat.card_congr
        (IsGalois.normalAutEquivQuotient P).symm.toEquiv
    _ = P.index := by
      rw [P.index_eq_card]
    _ = cyclicDegreePrime (K := K) (L := L) hdegree :=
      cyclicPrimeDegreeSubgroup_index
        (K := K) (L := L) hdegree

theorem cyclicPrimeDegreeIntermediate_top_finrank
    (hdegree : 1 < Module.finrank K L) :
    Module.finrank
        (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree)
        L =
      Module.finrank K L /
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  unfold cyclicPrimeDegreeIntermediate
  rw [IntermediateField.finrank_fixedField_eq_card,
    cyclicPrimeDegreeSubgroup_card]

noncomputable instance cyclicPrimeDegreeIntermediate_top_isGalois
    (hdegree : 1 < Module.finrank K L) :
    IsGalois
      (cyclicPrimeDegreeIntermediate
        (K := K) (L := L) hdegree)
      L := by
  unfold cyclicPrimeDegreeIntermediate
  exact
    IsGalois.of_fixed_field L
      (cyclicPrimeDegreeSubgroup
        (K := K) (L := L) hdegree)

noncomputable instance cyclicPrimeDegreeIntermediate_base_isCyclic
    (hdegree : 1 < Module.finrank K L) :
    IsCyclic
      (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree ≃ₐ[K]
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree) := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let : P.Normal :=
    cyclicPrimeDegreeSubgroup_normal
      (K := K) (L := L) hdegree
  exact
    (IsGalois.normalAutEquivQuotient P).isCyclic.mp
      (isCyclic_of_surjective
        (QuotientGroup.mk' P)
        (QuotientGroup.mk'_surjective P))

noncomputable instance cyclicPrimeDegreeIntermediate_top_isCyclic
    (hdegree : 1 < Module.finrank K L) :
    IsCyclic
      (L ≃ₐ[
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree] L) := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  exact
    (IntermediateField.subgroupEquivAlgEquiv P).isCyclic.mp
      (inferInstance : IsCyclic P)
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.OrbitCardinality
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

open scoped Pointwise
open Algebra Module

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem orbit_eq_singleton_of_le_stabilizer
    {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {x : X} (hH : H ≤ MulAction.stabilizer G x) :
    MulAction.orbit H x = {x} := by
  ext y
  constructor
  · intro hy
    rw [Set.mem_singleton_iff]
    rcases MulAction.mem_orbit_iff.mp hy with ⟨σ, hσ⟩
    rw [← hσ]
    exact (MulAction.mem_stabilizer_iff.mp (hH σ.property))
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact MulAction.mem_orbit_self x

theorem dedekindTower_decompositionGroup_orbit_eq_singleton
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    MulAction.orbit (decompositionGroup P G) P = {P} := by
  exact orbit_eq_singleton_of_le_stabilizer
    (decompositionGroup P G)
    (fun σ hσ => (mem_decompositionGroup_iff (P := P) (G := G) (σ := σ)).1 hσ)

theorem dedekindTower_decompositionGroup_orbit_ncard_eq_one
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    (MulAction.orbit (decompositionGroup P G) P).ncard = 1 := by
  rw [dedekindTower_decompositionGroup_orbit_eq_singleton (B := B) P G]
  simp

theorem dedekindRamification_inertiaGroup_orbit_eq_singleton
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    MulAction.orbit (inertiaGroup P G) P = {P} := by
  exact orbit_eq_singleton_of_le_stabilizer
    (inertiaGroup P G)
    (fun σ hσ => Ideal.inertia_le_stabilizer (M := G) P hσ)

theorem dedekindRamification_inertiaGroup_orbit_ncard_eq_one
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    (MulAction.orbit (inertiaGroup P G) P).ncard = 1 := by
  rw [dedekindRamification_inertiaGroup_orbit_eq_singleton (B := B) P G]
  simp

theorem dedekindRamification_inertiaGroup_decompositionGroup_eq_top
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    decompositionGroup P (inertiaGroup P G) = ⊤ := by
  apply le_antisymm le_top
  intro σ _hσ
  rw [mem_decompositionGroup_iff]
  change (σ : G) • P = P
  exact Ideal.inertia_le_stabilizer (M := G) P σ.property

theorem dedekindRamification_inertiaGroup_inertiaGroup_eq_top
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    inertiaGroup P (inertiaGroup P G) = ⊤ := by
  apply le_antisymm le_top
  intro σ _hσ
  rw [mem_inertiaGroup_iff]
  intro x
  exact σ.property x

theorem dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      P.ramificationIdx A * P.inertiaDeg A := by
  rw [dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
    (A := A) (B := B) p hp P G]
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P G]

theorem dedekindTower_ramificationIdxIn_mul_inertiaDegIn_eq_card_of_nonsplit
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hnonsplit : (p.primesOver B).ncard = 1) :
    Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B = Nat.card G := by
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  rwa [hnonsplit, one_mul] at hfund

theorem dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hnonsplit : (p.primesOver B).ncard = 1) :
    P.ramificationIdx A * P.inertiaDeg A =
      Nat.card G := by
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    ← Ideal.inertiaDegIn_eq_inertiaDeg p P G]
  exact
    dedekindTower_ramificationIdxIn_mul_inertiaDegIn_eq_card_of_nonsplit
      (A := A) (B := B) p hp G hnonsplit

theorem inertia_card_eq_ramificationIdx
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) (P : Ideal B) [P.LiesOver p] [P.IsPrime] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (inertiaGroup P G) =
      P.ramificationIdx A := by
  rw [dedekindRamification_inertia_card_eq_ramificationIdxIn
    (A := A) (B := B) p P G hp]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx p P G

theorem dedekindRamification_separable_residue_cardinalities
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (inertiaGroup P G) =
        P.ramificationIdx A ∧
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        P.inertiaDeg A := by
  exact
    ⟨inertia_card_eq_ramificationIdx
        (A := A) (B := B) p P G hp,
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := A) (B := B) p P G⟩

end Dedekind
end HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.NumberFieldPrimes
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra NumberField
open scoped Pointwise

noncomputable local instance instanceNumberFieldPrimes1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


variable {K L : Type*}
variable [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

theorem dedekindTower_decompositionFieldPrime_primesOver_ncard_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime]
    [Finite G] [IsGaloisGroup G K L] :
    ((decompositionFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L)).ncard =
      1 := by
  let :
      IsGaloisGroup (decompositionGroup P G)
        (decompositionField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (decompositionGroup P G)
  let :
      IsGaloisGroup (decompositionGroup P G)
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (decompositionGroup P G)
      (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
      (decompositionField (K := K) (L := L) G P) L
  have horbit :
      MulAction.orbit (decompositionGroup P G) P =
        (decompositionFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L) := by
    exact
      IsInvariant.orbit_eq_primesOver
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
        (decompositionGroup P G)
        (decompositionFieldPrime (K := K) (L := L) G P) P
  rw [← horbit]
  exact dedekindTower_decompositionGroup_orbit_ncard_eq_one P G

theorem dedekindTower_decompositionFieldPrime_product_eq_base_product
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L] :
    Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P *
        P.inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
      Ideal.ramificationIdx' (basePrime (K := K) P) P *
        P.inertiaDeg (𝓞 K) := by
  let :
      IsGaloisGroup (decompositionGroup P G)
        (decompositionField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (decompositionGroup P G)
  let :
      IsGaloisGroup (decompositionGroup P G)
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (decompositionGroup P G)
      (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
      (decompositionField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := decompositionField (K := K) (L := L) G P) (L := L)
  have : Module.Finite (𝓞 K) (𝓞 L) :=
    ringOfIntegers_moduleFinite (K := K) (L := L)
  have htop :
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P *
          P.inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) =
        Nat.card (decompositionGroup P G) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (decompositionFieldPrime (K := K) (L := L) G P) P
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)]
    exact
      dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
        (A := 𝓞 (decompositionField (K := K) (L := L) G P))
        (B := 𝓞 L)
        (p := decompositionFieldPrime (K := K) (L := L) G P)
        (P := P)
        (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
        (decompositionGroup P G)
        (dedekindTower_decompositionFieldPrime_primesOver_ncard_eq_one
          (K := K) (L := L) G P)
  have hbase :
      Nat.card (decompositionGroup P G) =
        Ideal.ramificationIdx' (basePrime (K := K) P) P *
          P.inertiaDeg (𝓞 K) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (basePrime (K := K) P) P (basePrime_ne_bot (K := K) P)]
    exact
      dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) (basePrime_ne_bot (K := K) P) P G
  exact htop.trans hbase

theorem dedekindTower_decompositionFieldPrime_tower_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L] :
    Ideal.ramificationIdx' (basePrime (K := K) P) (decompositionFieldPrime (K := K) (L := L) G P) = 1 ∧
      (decompositionFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 K) = 1 ∧
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have :
      Module.Finite
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := decompositionField (K := K) (L := L) G P) (L := L)
  have hPZ_ne :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
  have hp_ne :
      Ideal.map (algebraMap (𝓞 K) (𝓞 L))
          (basePrime (K := K) P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (basePrime_ne_bot (K := K) P)
  have hPZ_le :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≤ P := by
    rw [decompositionFieldPrime, Ideal.under_def]
    exact Ideal.map_comap_le
  exact
    dedekindTower_ideal_tower_invariants_of_top_product
      (A := 𝓞 K)
      (B := 𝓞 (decompositionField (K := K) (L := L) G P))
      (C := 𝓞 L)
      (p := basePrime (K := K) P)
      (P := decompositionFieldPrime (K := K) (L := L) G P)
      (Q := P)
      hPZ_ne hp_ne hPZ_le
      (dedekindTower_decompositionFieldPrime_product_eq_base_product
        (K := K) (L := L) G P)

theorem dedekindRamification_inertiaFieldPrime_primesOver_ncard_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime]
    [Finite G] [IsGaloisGroup G K L] :
    ((inertiaFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L)).ncard =
      1 := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have horbit :
      MulAction.orbit (inertiaGroup P G) P =
        (inertiaFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L) := by
    exact
      IsInvariant.orbit_eq_primesOver
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
        (inertiaGroup P G)
        (inertiaFieldPrime (K := K) (L := L) G P) P
  rw [← horbit]
  exact dedekindRamification_inertiaGroup_orbit_ncard_eq_one P G

theorem dedekindRamification_inertiaFieldPrime_product_eq_base_ramificationIdx
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P *
        P.inertiaDeg
          (𝓞 (inertiaField (K := K) (L := L) G P)) =
      Ideal.ramificationIdx' (basePrime (K := K) P) P := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have : Module.Finite (𝓞 K) (𝓞 L) :=
    ringOfIntegers_moduleFinite (K := K) (L := L)
  have htop :
      Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P *
          P.inertiaDeg
            (𝓞 (inertiaField (K := K) (L := L) G P)) =
        Nat.card (inertiaGroup P G) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (inertiaFieldPrime (K := K) (L := L) G P) P
      (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)]
    exact
      dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
        (A := 𝓞 (inertiaField (K := K) (L := L) G P))
        (B := 𝓞 L)
        (p := inertiaFieldPrime (K := K) (L := L) G P)
        (P := P)
        (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)
        (inertiaGroup P G)
        (dedekindRamification_inertiaFieldPrime_primesOver_ncard_eq_one
          (K := K) (L := L) G P)
  have hbase :
      Nat.card (inertiaGroup P G) =
        Ideal.ramificationIdx' (basePrime (K := K) P) P := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (basePrime (K := K) P) P (basePrime_ne_bot (K := K) P)]
    exact
      inertia_card_eq_ramificationIdx
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)
  exact htop.trans hbase

omit [NumberField K] [NumberField L] in

theorem dedekindRamification_inertiaFieldPrime_residue_isSeparable
    (P : Ideal (𝓞 L)) [P.IsMaximal]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Algebra.IsSeparable
      ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
        inertiaFieldPrime (K := K) (L := L) G P)
      ((𝓞 L) ⧸ P) := by
  have hKT :=
    (inertiaFieldPrime (K := K) (L := L) G P).over_def
      (basePrime (K := K) P)
  have hTL :=
    P.over_def (inertiaFieldPrime (K := K) (L := L) G P)
  have hKL :=
    P.over_def (basePrime (K := K) P)
  let :
      Algebra ((𝓞 K) ⧸ basePrime (K := K) P)
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hKT.le
  let :
      Algebra
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hTL.le
  let :
      Algebra ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hKL.le
  let :
      IsScalarTower
        ((𝓞 K) ⧸ basePrime (K := K) P)
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    IsScalarTower.of_algebraMap_eq <| by
      rintro ⟨x⟩
      exact
        congr_arg _
          (IsScalarTower.algebraMap_apply
            (𝓞 K) (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) x)
  exact
    Algebra.isSeparable_tower_top_of_isSeparable
      ((𝓞 K) ⧸ basePrime (K := K) P)
      ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
        inertiaFieldPrime (K := K) (L := L) G P)
      ((𝓞 L) ⧸ P)

theorem dedekindRamification_inertiaFieldPrime_inertiaDeg_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have :
      Algebra.IsSeparable
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    dedekindRamification_inertiaFieldPrime_residue_isSeparable (K := K) (L := L) G P
  have hquot :
      Nat.card
          (decompositionGroup P (inertiaGroup P G) ⧸
            (inertiaGroup P (inertiaGroup P G)).subgroupOf
              (decompositionGroup P (inertiaGroup P G))) =
        P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) := by
    exact
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := 𝓞 (inertiaField (K := K) (L := L) G P)) (B := 𝓞 L)
        (inertiaFieldPrime (K := K) (L := L) G P) P (inertiaGroup P G)
  have hsubtop :
      (inertiaGroup P (inertiaGroup P G)).subgroupOf
          (decompositionGroup P (inertiaGroup P G)) = ⊤ := by
    rw [dedekindRamification_inertiaGroup_inertiaGroup_eq_top (B := 𝓞 L) P G,
      dedekindRamification_inertiaGroup_decompositionGroup_eq_top (B := 𝓞 L) P G,
      Subgroup.top_subgroupOf]
  have hquot_one :
      Nat.card
          (decompositionGroup P (inertiaGroup P G) ⧸
            (inertiaGroup P (inertiaGroup P G)).subgroupOf
              (decompositionGroup P (inertiaGroup P G))) = 1 := by
    rw [hsubtop]
    exact
      Nat.card_eq_one_iff_unique.mpr
        ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
  exact hquot.symm.trans hquot_one

theorem dedekindRamification_inertiaFieldPrime_top_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 := by
  have hf :
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 :=
    dedekindRamification_inertiaFieldPrime_inertiaDeg_eq_one (K := K) (L := L) G P
  refine ⟨?_, hf⟩
  have hprod :=
    dedekindRamification_inertiaFieldPrime_product_eq_base_ramificationIdx
      (K := K) (L := L) G P
  rwa [hf, mul_one] at hprod

theorem dedekindRamification_inertiaFieldPrime_middle_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
      (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have hPT_ne :
      Ideal.map
          (algebraMap
            (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L))
          (inertiaFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)
  have hPZ_ne :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
  have hPT_le :
      Ideal.map
          (algebraMap
            (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L))
          (inertiaFieldPrime (K := K) (L := L) G P) ≤ P := by
    rw [inertiaFieldPrime, Ideal.under_def]
    exact Ideal.map_comap_le
  have htop :=
    dedekindRamification_inertiaFieldPrime_top_invariants (K := K) (L := L) G P
  have hdecomposition :=
    dedekindTower_decompositionFieldPrime_tower_invariants
      (K := K) (L := L) G P
  have heTop :
      Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P :=
    htop.1.trans hdecomposition.2.2.1.symm
  have hmiddle :
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
        (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) =
          P.inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) :=
    dedekindRamification_ideal_tower_middle_invariants_of_top_invariants
      (A := 𝓞 (decompositionField (K := K) (L := L) G P))
      (B := 𝓞 (inertiaField (K := K) (L := L) G P))
      (C := 𝓞 L)
      (p := decompositionFieldPrime (K := K) (L := L) G P)
      (P := inertiaFieldPrime (K := K) (L := L) G P)
      (Q := P)
      hPT_ne hPZ_ne hPT_le heTop htop.2
  exact ⟨hmiddle.1, hmiddle.2.trans hdecomposition.2.2.2⟩

theorem dedekindRamification_inertiaField_finrank_eq_base_ramificationIdx
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Module.finrank (inertiaField (K := K) (L := L) G P) L =
      P.ramificationIdx (𝓞 K) := by
  calc
    Module.finrank (inertiaField (K := K) (L := L) G P) L =
        Nat.card (inertiaGroup P G) :=
      dedekindRamification_inertiaField_finrank_eq_inertia_card
        (K := K) (L := L) G P
    _ =
        P.ramificationIdx (𝓞 K) := by
      exact
        inertia_card_eq_ramificationIdx
          (A := 𝓞 K) (B := 𝓞 L)
          (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)

theorem dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_base_inertiaDeg
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
      P.inertiaDeg (𝓞 K) := by
  calc
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) :=
      dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_quotient_card
        (K := K) (L := L) G P
    _ =
        P.inertiaDeg (𝓞 K) := by
      exact
        dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
          (A := 𝓞 K) (B := 𝓞 L) (basePrime (K := K) P) P G

theorem dedekindRamification_inertiaField_degree_cardinalities
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Nat.card (inertiaGroup P G) =
        P.ramificationIdx (𝓞 K) ∧
      Module.finrank (inertiaField (K := K) (L := L) G P) L =
        P.ramificationIdx (𝓞 K) ∧
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        P.inertiaDeg (𝓞 K) ∧
      Module.finrank (decompositionField (K := K) (L := L) G P)
          (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        P.inertiaDeg (𝓞 K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      inertia_card_eq_ramificationIdx
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)
  · exact
      dedekindRamification_inertiaField_finrank_eq_base_ramificationIdx
        (K := K) (L := L) G P
  · exact
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := 𝓞 K) (B := 𝓞 L) (basePrime (K := K) P) P G
  · exact
      dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_base_inertiaDeg
        (K := K) (L := L) G P

theorem dedekindRamification_inertiaFieldPrime_tower_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 ∧
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
      (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have htop :=
    dedekindRamification_inertiaFieldPrime_top_invariants (K := K) (L := L) G P
  have hmiddle :=
    dedekindRamification_inertiaFieldPrime_middle_invariants (K := K) (L := L) G P
  exact ⟨htop.1, htop.2, hmiddle.1, hmiddle.2⟩

omit [SMulCommClass G K L] in

theorem inertiaGroup_eq_bot_iff_isUnramifiedAt
    {P : Ideal (𝓞 L)} [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    inertiaGroup P G = ⊥ ↔ Algebra.IsUnramifiedAt (𝓞 K) P := by
  have hunram :
      Algebra.IsUnramifiedAt (𝓞 K) P ↔
        P.ramificationIdx (𝓞 K) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (q := P) (R := 𝓞 K)).symm
  have hram :
      inertiaGroup P G = ⊥ ↔
        P.ramificationIdx (𝓞 K) = 1 := by
    rw [← Subgroup.card_eq_one,
      inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 L)
      (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)]
  exact hram.trans hunram.symm

theorem dedekindRamification_inertiaField_eq_top_iff_isUnramifiedAt
    {P : Ideal (𝓞 L)} [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    inertiaField (K := K) (L := L) G P = ⊤ ↔
      Algebra.IsUnramifiedAt (𝓞 K) P :=
  (dedekindRamification_inertiaField_eq_top_iff_inertiaGroup_eq_bot
    (K := K) (L := L) (G := G) (P := P)).trans
    (inertiaGroup_eq_bot_iff_isUnramifiedAt
      (K := K) (L := L) (G := G) (P := P))

end Dedekind
end HilbertRamification
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.NormTopology
section
noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

def normSubgroup (A : Rep ℤ G) (L : FiniteGaloisSubextension K) :
    AddSubgroup (ambientFixedAddSubgroup A K) := by
  letI := L.finite
  exact finiteNormSubgroup A K L.field L.below

theorem normSubgroup_compositum_le_left
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₁ := by
  simpa [normSubgroup] using
    ClassFormation.FiniteGaloisSubextension.finiteNormSubgroup_compositum_le_left A L₁ L₂

theorem normSubgroup_compositum_le_right
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₂ := by
  simpa [normSubgroup] using
    ClassFormation.FiniteGaloisSubextension.finiteNormSubgroup_compositum_le_right A L₁ L₂

end FiniteGaloisSubextension

open FiniteGaloisSubextension

abbrev normFilterBasis (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddGroupFilterBasis (ambientFixedAddSubgroup A K) :=
  addGroupFilterBasisOfComm
    {U | ∃ L : FiniteGaloisSubextension K,
      U = (normSubgroup A L : Set (ambientFixedAddSubgroup A K))}
    (by
      refine ⟨(normSubgroup A (FiniteGaloisSubextension.refl K) :
        Set (ambientFixedAddSubgroup A K)), ?_⟩
      exact ⟨FiniteGaloisSubextension.refl K, rfl⟩)
    (by
      rintro U V ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
      refine ⟨(normSubgroup A (L₁.compositum L₂) :
        Set (ambientFixedAddSubgroup A K)),
        ⟨L₁.compositum L₂, rfl⟩, ?_⟩
      intro x hx
      exact ⟨normSubgroup_compositum_le_left A L₁ L₂ hx,
        normSubgroup_compositum_le_right A L₁ L₂ hx⟩)
    (by
      rintro _ ⟨L, rfl⟩
      exact (normSubgroup A L).zero_mem)
    (by
      rintro _ ⟨L, rfl⟩
      refine ⟨(normSubgroup A L : Set (ambientFixedAddSubgroup A K)),
        ⟨L, rfl⟩, ?_⟩
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact (normSubgroup A L).add_mem ha hb)
    (by
      rintro _ ⟨L, rfl⟩
      refine ⟨(normSubgroup A L : Set (ambientFixedAddSubgroup A K)),
        ⟨L, rfl⟩, ?_⟩
      intro x hx
      exact (normSubgroup A L).neg_mem hx)

abbrev normTopology (A : Rep ℤ G) (K : ClosedSubgroup G) :
    TopologicalSpace (ambientFixedAddSubgroup A K) :=
  (normFilterBasis A K).topology

def WithNormTopology (A : Rep ℤ G) (K : ClosedSubgroup G) : Type _ :=
  WithTopology
    (ambientFixedAddSubgroup A K) (normTopology A K)

instance withNormTopology.instTopologicalSpace
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    TopologicalSpace (WithNormTopology A K) := by
  unfold WithNormTopology
  infer_instance

instance withNormTopology.instAddCommGroup
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddCommGroup (WithNormTopology A K) := by
  unfold WithNormTopology
  exact
    (WithTopology.equiv
      (ambientFixedAddSubgroup A K) (normTopology A K)).addCommGroup

def withNormTopologyEquiv (A : Rep ℤ G) (K : ClosedSubgroup G) :
    WithNormTopology A K ≃ ambientFixedAddSubgroup A K := by
  unfold WithNormTopology
  exact WithTopology.equiv (ambientFixedAddSubgroup A K) (normTopology A K)

def IsNormOpen (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) : Prop :=
  @IsOpen (ambientFixedAddSubgroup A K) (normTopology A K) s

def IsNormClosed (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) : Prop :=
  @IsClosed (ambientFixedAddSubgroup A K) (normTopology A K) s

def IsNormHausdorff (A : Rep ℤ G) (K : ClosedSubgroup G) : Prop :=
  T2Space (WithNormTopology A K)

def IsContinuousFromNormTopology
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    {β : Type*} [TopologicalSpace β]
    (f : ambientFixedAddSubgroup A K → β) : Prop :=
  @Continuous (ambientFixedAddSubgroup A K) β (normTopology A K) inferInstance f

def IsNormContinuous
    (A : Rep ℤ G) (L K : ClosedSubgroup G)
    (f : ambientFixedAddSubgroup A L → ambientFixedAddSubgroup A K) : Prop :=
  @Continuous (ambientFixedAddSubgroup A L) (ambientFixedAddSubgroup A K)
    (normTopology A L) (normTopology A K) f

private theorem isNormOpen_iff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K s ↔
      @IsOpen (ambientFixedAddSubgroup A K) (normTopology A K) s := by
  rfl

private theorem isNormClosed_iff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) :
    IsNormClosed A K s ↔
      @IsClosed (ambientFixedAddSubgroup A K) (normTopology A K) s := by
  rfl

private def withNormTopologyHomeomorph
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    @Homeomorph (WithNormTopology A K) (ambientFixedAddSubgroup A K)
      (inferInstance : TopologicalSpace (WithNormTopology A K))
      (normTopology A K) := by
  unfold WithNormTopology
  exact WithTopology.homeomorph

@[simp]
theorem mem_normFilterBasis_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (U : Set (ambientFixedAddSubgroup A K)) :
    U ∈ normFilterBasis A K ↔
      ∃ L : FiniteGaloisSubextension K,
        U = (normSubgroup A L : Set (ambientFixedAddSubgroup A K)) :=
  Iff.rfl

theorem normTopology_addSubgroup_isOpen_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K H ↔
      ∃ L : FiniteGaloisSubextension K, normSubgroup A L ≤ H := by
  rw [isNormOpen_iff_raw]
  let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K) :=
    (normFilterBasis A K).isTopologicalAddGroup
  constructor
  · intro hH
    have hnh : (H : Set (ambientFixedAddSubgroup A K)) ∈ nhds 0 :=
      hH.mem_nhds H.zero_mem
    rcases (normFilterBasis A K).nhds_zero_hasBasis.mem_iff.mp hnh with
      ⟨U, hU, hUH⟩
    rcases hU with ⟨L, rfl⟩
    exact ⟨L, hUH⟩
  · rintro ⟨L, hLH⟩
    apply H.isOpen_of_mem_nhds
    exact Filter.mem_of_superset
      ((normFilterBasis A K).mem_nhds_zero ⟨L, rfl⟩) hLH

theorem normSubgroup_isOpen
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (L : FiniteGaloisSubextension K) :
    IsNormOpen A K (normSubgroup A L) := by
  rw [normTopology_addSubgroup_isOpen_iff]
  exact ⟨L, le_rfl⟩

def universalNormSubgroup (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddSubgroup (ambientFixedAddSubgroup A K) :=
  ⨅ L : FiniteGaloisSubextension K, normSubgroup A L

@[simp]
theorem mem_universalNormSubgroup_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (a : ambientFixedAddSubgroup A K) :
    a ∈ universalNormSubgroup A K ↔
      ∀ L : FiniteGaloisSubextension K, a ∈ normSubgroup A L := by
  simp [universalNormSubgroup]

private theorem normTopology_hausdorff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    @T2Space (ambientFixedAddSubgroup A K) (normTopology A K) ↔
      universalNormSubgroup A K = ⊥ := by
  let B := normFilterBasis A K
  have hsInter : ⋂₀ B.sets =
      (universalNormSubgroup A K : Set (ambientFixedAddSubgroup A K)) := by
    ext a
    constructor
    · intro ha
      change a ∈ universalNormSubgroup A K
      rw [mem_universalNormSubgroup_iff]
      intro L
      exact ha (normSubgroup A L) ⟨L, rfl⟩
    · intro ha U hU
      rcases hU with ⟨L, rfl⟩
      exact (mem_universalNormSubgroup_iff A K a).1 ha L
  rw [B.t2Space_iff (t := normTopology A K) rfl, hsInter]
  constructor
  · intro h
    apply SetLike.coe_injective
    simpa using h
  · intro h
    have := congrArg
      (fun S : AddSubgroup (ambientFixedAddSubgroup A K) =>
        (S : Set (ambientFixedAddSubgroup A K))) h
    simpa using this

theorem normTopology_hausdorff
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    IsNormHausdorff A K ↔ universalNormSubgroup A K = ⊥ := by
  let modelHomeomorph := withNormTopologyHomeomorph A K
  constructor
  · intro hmodel
    let : T2Space (WithNormTopology A K) := hmodel
    let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
    let : T2Space (ambientFixedAddSubgroup A K) :=
      modelHomeomorph.t2Space
    exact (normTopology_hausdorff_raw A K).1 inferInstance
  · intro huniversal
    let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
    let : T2Space (ambientFixedAddSubgroup A K) :=
      (normTopology_hausdorff_raw A K).2 huniversal
    exact modelHomeomorph.symm.t2Space

theorem normTopology_open_iff_closed_finiteIndex_of_finite_normQuotients
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (hfinite : ∀ L : FiniteGaloisSubextension K,
      Finite (ambientFixedAddSubgroup A K ⧸ normSubgroup A L))
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K H ↔
      IsNormClosed A K H ∧
        Finite (ambientFixedAddSubgroup A K ⧸ H) := by
  let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K) :=
    (normFilterBasis A K).isTopologicalAddGroup
  constructor
  · intro hHmodel
    have hH := (isNormOpen_iff_raw A K H).1 hHmodel
    refine ⟨(isNormClosed_iff_raw A K H).2 (H.isClosed_of_isOpen hH), ?_⟩
    obtain ⟨L, hLH⟩ :=
      (normTopology_addSubgroup_isOpen_iff A K H).1 hHmodel
    let : Finite (ambientFixedAddSubgroup A K ⧸ normSubgroup A L) :=
      hfinite L
    let : (normSubgroup A L).FiniteIndex :=
      AddSubgroup.finiteIndex_of_finite_quotient
    let : H.FiniteIndex := AddSubgroup.finiteIndex_of_le hLH
    exact AddSubgroup.finite_quotient_of_finiteIndex
  · rintro ⟨hclosedModel, hfin⟩
    have hclosed := (isNormClosed_iff_raw A K H).1 hclosedModel
    let : Finite (ambientFixedAddSubgroup A K ⧸ H) := hfin
    let : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    exact (isNormOpen_iff_raw A K H).2
      (H.isOpen_of_isClosed_of_finiteIndex hclosed)

end ClassFormation
end
end


-- Catalan.Density.RationalPlaces
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma rational_natGenerator_below_mem
    (L : Type) [Field L] [NumberField L]
    (W : HeightOneSpectrum (𝓞 L)) :
    (Rat.HeightOneSpectrum.natGenerator (finitePlaceBelow (K := ℚ) W) : 𝓞 L) ∈ W.asIdeal := by
  let v₀ := finitePlaceBelow (K := ℚ) W
  let n := Rat.HeightOneSpectrum.natGenerator v₀
  have hmap := Rat.HeightOneSpectrum.span_natGenerator v₀
  have hzOQ : (n : 𝓞 ℚ) ∈ v₀.asIdeal := by
    have hcomp :
        (v₀.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).comap
            (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) = v₀.asIdeal :=
      Ideal.comap_map_of_bijective
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective
        (I := v₀.asIdeal)
    rw [← hcomp]
    change Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (n : 𝓞 ℚ) ∈
      v₀.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    rw [← hmap]
    simpa only [map_natCast] using Ideal.mem_span_singleton_self (n : ℤ)
  have hzunder : (n : 𝓞 ℚ) ∈ W.asIdeal.under (𝓞 ℚ) := by
    simpa only [v₀, finitePlaceBelow_asIdeal] using hzOQ
  have hzL : algebraMap (𝓞 ℚ) (𝓞 L) (n : 𝓞 ℚ) ∈ W.asIdeal :=
    (Ideal.mem_under (𝓞 ℚ) W.asIdeal).mp hzunder
  simpa only [v₀, n, map_natCast] using hzL

lemma finite_places_above_natSet
    (K : Type) [Field K] [NumberField K] (S : Finset ℕ) :
    {v : HeightOneSpectrum (𝓞 K) |
      Rat.HeightOneSpectrum.natGenerator (finitePlaceBelow (K := ℚ) v) ∈ S}.Finite := by
  let B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | Rat.HeightOneSpectrum.natGenerator v ∈ (S : Set ℕ)}
  have hB : B.Finite := by
    apply (S.finite_toSet.preimage (f := Rat.HeightOneSpectrum.natGenerator))
    intro v hv w hw h
    exact RayClass.rational_natGenerator_injective h
  have hpre := Set.Finite.preimage_finitePlaceBelow
    (K := ℚ) (L := K) hB
  simpa only [B, Set.mem_ofPred_eq, Finset.mem_coe] using hpre

end Catalan.A3
end
end

