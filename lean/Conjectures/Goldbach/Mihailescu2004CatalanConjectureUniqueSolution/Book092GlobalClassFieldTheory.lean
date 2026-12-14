import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book086GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book087GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book088GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book089AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.CoordinatePlaces
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

theorem exists_sUnitKummerCoordinatePlace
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
    letI : IsGalois Ni N :=
      enlargedSUnitKummerCyclicFixedField_isGalois
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    ∃ q : HeightOneSpectrum (𝓞 Ni),
      finitePlaceBelow (K := K) q =
          sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i ∧
        finitePlaceDecompositionGroup
            (K := Ni) (L := N) q =
          ⊤ := by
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
  let Ni :=
    enlargedSUnitKummerCyclicFixedField
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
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
  have h :=
    sUnitKummerChosenBasePlaces_mem_coordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  change ∃ q : HeightOneSpectrum (𝓞 Ni),
    finitePlaceBelow (K := K) q =
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i ∧
      finitePlaceDecompositionGroup
          (K := Ni) (L := N) q =
        ⊤ at h
  exact h

noncomputable def sUnitKummerCoordinatePlace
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
        (K := K) E n hmu r S)) :=
  Classical.choose
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)

@[simp]
theorem sUnitKummerCoordinatePlace_below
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
    finitePlaceBelow (K := K)
        (sUnitKummerCoordinatePlace
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :=
  (Classical.choose_spec
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)).1

@[simp]
theorem sUnitKummerCoordinatePlace_decompositionGroup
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
    letI : IsGalois Ni N :=
      enlargedSUnitKummerCyclicFixedField_isGalois
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    finitePlaceDecompositionGroup
        (K := Ni) (L := N)
        (sUnitKummerCoordinatePlace
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      ⊤ :=
  (Classical.choose_spec
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)).2

theorem sUnitKummerChosenBasePlace_not_mem_ramified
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
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∉
      ramifiedBaseFinitePlaces
        (K := K) (L := N) := by
  dsimp only
  intro hram
  apply
    sUnitKummerChosenBasePlaces_not_mem_avoided
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  unfold sUnitKummerAvoidedBasePlaces
  dsimp only
  exact
    Finset.mem_union_left _
      (Finset.mem_union_right _ hram)

theorem sUnitKummerChosenBasePlace_isUnramified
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
    ChosenFinitePlaceIsUnramified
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
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  apply
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
  by_contra hram
  apply
    sUnitKummerChosenBasePlace_not_mem_ramified
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  rw [mem_ramifiedBaseFinitePlaces_iff]
  exact
    ⟨_,
      finitePlaceExtensionCentre_liesOver
        (K := K)
        (L := N)
        _
        (chosenFinitePlaceExtension
          (L := N) _),
      hram⟩

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfinitePlaceArtin
section
open scoped BigOperators Classical IsMulCommutative NumberField
  NumberField.LiesOver
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open HilbertRamification
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

noncomputable def ramifiedInfinitePlaceConjugation
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    L ≃ₐ[K] L :=
  Classical.choose
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
theorem ramifiedInfinitePlaceConjugation_isConj
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (ramifiedInfinitePlaceConjugation
        (K := K) w hRamified) :=
  Classical.choose_spec
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
theorem ramifiedInfinitePlaceConjugation_sq
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    ramifiedInfinitePlaceConjugation
          (K := K) w hRamified *
        ramifiedInfinitePlaceConjugation
          (K := K) w hRamified =
      1 := by
  ext x
  simpa using
    NumberField.ComplexEmbedding.isConj_apply_apply
      (ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified) x

noncomputable def infinitePlaceArtinMonoidHomOfPlace
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    v.Completionˣ →* (L ≃ₐ[K] L) := by
  by_cases hUnramified : w.IsUnramified K
  · exact 1
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1
          else
            ramifiedInfinitePlaceConjugation
              (K := K) w hRamified
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp
          · simp [
              ramifiedInfinitePlaceConjugation_sq
                (K := K) w hRamified] }
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
    exact
      signToGalois.comp
        (LocalClassFieldTheory.realUnitsSign.comp
          completionUnitsEquivRealUnits.toMonoidHom)

noncomputable def chosenInfinitePlaceArtinMonoidHom
    (v : InfinitePlace K) :
    v.Completionˣ →* (L ≃ₐ[K] L) :=
  infinitePlaceArtinMonoidHomOfPlace
    (K := K) (L := L) v
    (chosenInfinitePlaceAbove
      (L := L) v)
    (chosenInfinitePlaceAbove_comap
      (L := L) v)

omit [NumberField K] [NumberField L] in

theorem chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v))
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ)) := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hvReal : v.IsReal := by
    rw [← hw]
    exact hRamified.isReal
  have hsign :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) =
        (-1 : ℤˣ) := by
    apply Units.ext
    simp [LocalClassFieldTheory.realUnitsSign]
  have hConj :=
    ramifiedInfinitePlaceConjugation_isConj
      (K := K) w hRamified
  change
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ))
  have hUnramified : ¬ w.IsUnramified K := hRamified
  have hUnramified' :
      ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
    simpa only [w] using hUnramified
  have hsignNe :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) ≠ 1 := by
    rw [hsign]
    decide
  unfold chosenInfinitePlaceArtinMonoidHom
  unfold infinitePlaceArtinMonoidHomOfPlace
  simp only [dite_eq_right hUnramified', MonoidHom.comp_apply]
  change
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (if
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv
                (-1 : v.Completionˣ)) =
            1 then
        1
      else
        ramifiedInfinitePlaceConjugation
          (K := K)
          (chosenInfinitePlaceAbove (L := L) v)
          hUnramified')
  rw [ite_eq_right hsignNe]
  simpa only [w] using hConj

end Galois

section AbelianTower

variable [IsAbelianGalois K L]

omit [NumberField K] [NumberField L] in

theorem infinitePlaceArtinMonoidHomOfPlace_eq
    (v : InfinitePlace K)
    (w w' : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hw' : w'.comap (algebraMap K L) = v) :
    infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w' hw' := by
  obtain ⟨g, hg⟩ :=
    InfinitePlace.exists_smul_eq_of_comap_eq
      (hw.trans hw'.symm)
  have hUnramified :
      w.IsUnramified K ↔ w'.IsUnramified K := by
    rw [InfinitePlace.isUnramified_iff,
      InfinitePlace.isUnramified_iff, hw, hw']
    rw [← hg, InfinitePlace.isReal_smul_iff]
  by_cases hwUnramified : w.IsUnramified K
  · have hw'Unramified : w'.IsUnramified K :=
      hUnramified.mp hwUnramified
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hwUnramified, hw'Unramified]
  · have hw'Unramified : ¬ w'.IsUnramified K :=
      fun h => hwUnramified (hUnramified.mpr h)
    have hwRamified : w.IsRamified K := hwUnramified
    have hw'Ramified : w'.IsRamified K := hw'Unramified
    let sigma :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hwRamified
    let sigma' :=
      ramifiedInfinitePlaceConjugation
        (K := K) w' hw'Ramified
    have hsigma :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hwRamified
    have hsigma' :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w' hw'Ramified
    have hsigmaMem :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w := by
      rw [← InfinitePlace.mk_embedding w,
        InfinitePlace.mem_stabilizer_mk_iff]
      exact Or.inr hsigma
    have hsigmaMem' :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w' := by
      rw [← hg]
      rw [MulAction.mem_stabilizer_iff] at hsigmaMem
      rw [MulAction.mem_stabilizer_iff]
      calc
        sigma • (g • w) =
            (sigma * g) • w :=
          (mul_smul sigma g w).symm
        _ = (g * sigma) • w := by
          rw [mul_comm]
        _ = g • (sigma • w) :=
          mul_smul g sigma w
        _ = g • w := by
          rw [hsigmaMem]
    have hsigmaNe : sigma ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hsigma).2
        (InfinitePlace.isComplex_iff.mp
          hwRamified.isComplex)
    have hsigmaAtW' :
        NumberField.ComplexEmbedding.IsConj
          (InfinitePlace.embedding w') sigma := by
      rw [← InfinitePlace.mk_embedding w',
        InfinitePlace.mem_stabilizer_mk_iff] at hsigmaMem'
      exact hsigmaMem'.resolve_left hsigmaNe
    have hsigmaEq : sigma = sigma' :=
      hsigmaAtW'.ext hsigma'
    apply MonoidHom.ext
    intro x
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hwUnramified, hw'Unramified,
      sigma, sigma', hsigmaEq]

omit [NumberField K] [NumberField L] in

theorem infinitePlaceArtinMonoidHomOfPlace_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsGalois K E]
    (v : InfinitePlace K)
    (wL : InfinitePlace L)
    (hwL : wL.comap (algebraMap K L) = v)
    (hwE :
      (wL.comap (algebraMap E L)).comap
          (algebraMap K E) = v) :
    (AlgEquiv.restrictNormalHom E).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K) (L := L) v wL hwL) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v
        (wL.comap (algebraMap E L)) hwE := by
  let wE := wL.comap (algebraMap E L)
  by_cases hLUnramified : wL.IsUnramified K
  · have hEUnramified : wE.IsUnramified K :=
      hLUnramified.comap E
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hLUnramified, hEUnramified, wE]
  · have hLRamified : wL.IsRamified K :=
      hLUnramified
    have hvReal : v.IsReal := by
      rw [← hwL]
      exact hLRamified.isReal
    let sigmaL :=
      ramifiedInfinitePlaceConjugation
        (K := K) wL hLRamified
    let sigmaR : E ≃ₐ[K] E :=
      AlgEquiv.restrictNormalHom E sigmaL
    have hsigmaL :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) wL hLRamified
    let phi : E →+* ℂ :=
      (InfinitePlace.embedding wL).comp
        (algebraMap E L)
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaR := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding wL
              (algebraMap E L x)) =
          InfinitePlace.embedding wL
            (algebraMap E L (sigmaR x))
      rw [show
        algebraMap E L (sigmaR x) =
          sigmaL (algebraMap E L x) by
          dsimp [sigmaR]
          exact AlgEquiv.restrictNormal_commutes sigmaL E x]
      exact (hsigmaL.eq (algebraMap E L x)).symm
    have hmk : InfinitePlace.mk phi = wE := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding wL).comp
              (algebraMap E L)) =
          wL.comap (algebraMap E L)
      conv_rhs => rw [← InfinitePlace.mk_embedding wL]
      rw [InfinitePlace.comap_mk]
    by_cases hEUnramified : wE.IsUnramified K
    · have hEUnramified' :
          (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hsigmaR : sigmaR = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hEUnramified)
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hLUnramified, dite_eq_left hEUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · simp
      · simpa [sigmaR, sigmaL] using hsigmaR
    · have hEUnramified' :
          ¬ (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hERamified : wE.IsRamified K :=
        hEUnramified
      let sigmaE :=
        ramifiedInfinitePlaceConjugation
          (K := K) wE hERamified
      have hsigmaE :=
        ramifiedInfinitePlaceConjugation_isConj
          (K := K) wE hERamified
      have hsigmaRNe : sigmaR ≠ 1 := by
        intro hsigmaR
        have :
            (InfinitePlace.mk phi).IsUnramified K :=
          hphi.isUnramified_mk_iff.mpr hsigmaR
        exact hEUnramified (hmk ▸ this)
      have hsigmaRMem :
          sigmaR ∈
            MulAction.stabilizer (E ≃ₐ[K] E) wE := by
        rw [← hmk,
          InfinitePlace.mem_stabilizer_mk_iff]
        exact Or.inr hphi
      have hsigmaRAtWE :
          NumberField.ComplexEmbedding.IsConj
            (InfinitePlace.embedding wE) sigmaR := by
        rw [← InfinitePlace.mk_embedding wE,
          InfinitePlace.mem_stabilizer_mk_iff] at hsigmaRMem
        exact hsigmaRMem.resolve_left hsigmaRNe
      have hsigmaREq : sigmaR = sigmaE :=
        hsigmaRAtWE.ext hsigmaE
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hLUnramified, dite_eq_right hEUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · simp
      · simpa [sigmaR, sigmaL, sigmaE] using hsigmaREq

theorem infinitePlace_normUnits_real_complex_pos
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWComplex : W.IsComplex)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    0 <
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x :
            v.Completion) := by
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  let eReal :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eComplex :
      W.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex
      hWComplex
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℂ) eReal =
        RingHom.comp eComplex
          (algebraMap v.Completion W.Completion) := by
    ext z
    simp [eReal, eComplex]
  have hNorm :=
    LocalClassFieldTheory.normUnits_map_ringEquiv
      eReal eComplex hCompatible x
  have hNormVal := congrArg Units.val hNorm
  change
    0 <
      ((Units.mapEquiv eReal.toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) : ℝˣ) : ℝ)
  rw [hNormVal]
  change
    0 <
      Algebra.norm ℝ
        (eComplex (x : W.Completion))
  rw [Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (map_ne_zero eComplex).2 (Units.ne_zero x)

theorem infinitePlace_normUnits_real_real
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWReal : W.IsReal)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) =
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hWReal).toMulEquiv x := by
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  let eBase :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eExtension :
      W.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hWReal
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℝ) eBase =
        RingHom.comp eExtension
          (algebraMap v.Completion W.Completion) := by
    ext z
    change
      InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hvReal z =
        InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hWReal ((algebraMap v.Completion W.Completion) z)
    apply Complex.ofReal_injective
    simpa only [
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        W (v := v)).symm
  simpa only [
    LocalFieldTheory.normUnits,
    Algebra.norm_self,
    Units.map_id,
    MonoidHom.id_apply
  ] using
    LocalClassFieldTheory.normUnits_map_ringEquiv
      eBase eExtension hCompatible x

omit [NumberField L] in

theorem infinitePlaceArtinMonoidHomOfPlace_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (w' : InfinitePlace L')
    (hW : W.comap (algebraMap K K') = v)
    (hw' : w'.comap (algebraMap K' L') = W) :
    let w := w'.comap (algebraMap L L')
    let hw : w.comap (algebraMap K L) = v := by
      dsimp only [w]
      rw [← InfinitePlace.comap_comp,
        ← IsScalarTower.algebraMap_eq K L L',
        IsScalarTower.algebraMap_eq K K' L',
        InfinitePlace.comap_comp, hw', hW]
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K') (L := L') W w' hw') =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  let w := w'.comap (algebraMap L L')
  have hw :
      w.comap (algebraMap K L) = v := by
    dsimp only [w]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K L L',
      IsScalarTower.algebraMap_eq K K' L',
      InfinitePlace.comap_comp, hw', hW]
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  dsimp only
  by_cases hUpperUnramified : w'.IsUnramified K'
  · by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_left hUpperUnramified, dite_eq_left hLowerUnramified']
      simp
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      have hvReal : v.IsReal := by
        rw [← hw]
        exact hLowerRamified.isReal
      have hw'Complex : w'.IsComplex := by
        rw [← InfinitePlace.not_isReal_iff_isComplex]
        intro hw'Real
        have hwReal : w.IsReal := by
          exact hw'Real.comap (algebraMap L L')
        exact
          (InfinitePlace.not_isComplex_iff_isReal.mpr
            hwReal) hLowerRamified.isComplex
      have hWComplex : W.IsComplex := by
        rcases
            InfinitePlace.isUnramified_iff.mp
              hUpperUnramified with
          hw'Real | hWComplex
        · exact
            (InfinitePlace.not_isReal_iff_isComplex.mpr
              hw'Complex hw'Real).elim
        · simpa only [hw'] using hWComplex
      apply MonoidHom.ext
      intro x
      have hPositive :=
        infinitePlace_normUnits_real_complex_pos
          (K := K) v W hW hvReal hWComplex x
      have hSign :
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv
                (LocalFieldTheory.normUnits
                  v.Completion W.Completion x)) =
            1 :=
        MonoidHom.mem_ker.mp
          ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff _).2
            hPositive)
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_left hUpperUnramified, dite_eq_right hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · exact map_one _
      · exact (hsign hSign).elim
  · have hUpperRamified : w'.IsRamified K' :=
      hUpperUnramified
    have hWReal : W.IsReal := by
      rw [← hw']
      exact hUpperRamified.isReal
    have hvReal : v.IsReal := by
      rw [← hW]
      exact hWReal.comap (algebraMap K K')
    let sigmaUpper :=
      ramifiedInfinitePlaceConjugation
        (K := K') w' hUpperRamified
    let sigmaRestricted : L ≃ₐ[K] L :=
      ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)) sigmaUpper
    have hSigmaUpper :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K') w' hUpperRamified
    let phi : L →+* ℂ :=
      (InfinitePlace.embedding w').comp
        (algebraMap L L')
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaRestricted := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding w'
              (algebraMap L L' x)) =
          InfinitePlace.embedding w'
            (algebraMap L L' (sigmaRestricted x))
      rw [show
        algebraMap L L' (sigmaRestricted x) =
          sigmaUpper (algebraMap L L' x) by
          dsimp [sigmaRestricted]
          change
            algebraMap L L'
                ((AlgEquiv.restrictNormal
                  (AlgEquiv.restrictScalars K sigmaUpper) L) x) =
              sigmaUpper (algebraMap L L' x)
          rw [AlgEquiv.restrictNormal_commutes]
          rfl]
      exact (hSigmaUpper.eq (algebraMap L L' x)).symm
    have hmk : InfinitePlace.mk phi = w := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding w').comp
              (algebraMap L L')) =
          w'.comap (algebraMap L L')
      conv_rhs => rw [← InfinitePlace.mk_embedding w']
      rw [InfinitePlace.comap_mk]
    have hSign (x : W.Completionˣ) :
        LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hWReal).toMulEquiv x) =
          LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv
              (LocalFieldTheory.normUnits
                v.Completion W.Completion x)) := by
      rw [infinitePlace_normUnits_real_real
        (K := K) v W hW hvReal hWReal x]
    by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hSigmaRestricted : sigmaRestricted = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hLowerUnramified)
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hUpperUnramified, dite_eq_left hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · change
          ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K)) 1 =
            1
        exact map_one _
      · simpa [sigmaRestricted, sigmaUpper] using hSigmaRestricted
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      let sigmaLower :=
        ramifiedInfinitePlaceConjugation
          (K := K) w hLowerRamified
      have hSigmaLower :=
        ramifiedInfinitePlaceConjugation_isConj
          (K := K) w hLowerRamified
      have hSigmaRestrictedNe :
          sigmaRestricted ≠ 1 := by
        intro hSigmaRestricted
        have :
            (InfinitePlace.mk phi).IsUnramified K :=
          hphi.isUnramified_mk_iff.mpr
            hSigmaRestricted
        exact hLowerUnramified (hmk ▸ this)
      have hSigmaRestrictedMem :
          sigmaRestricted ∈
            MulAction.stabilizer
              (L ≃ₐ[K] L) w := by
        rw [← hmk,
          InfinitePlace.mem_stabilizer_mk_iff]
        exact Or.inr hphi
      have hSigmaRestrictedAtW :
          NumberField.ComplexEmbedding.IsConj
            (InfinitePlace.embedding w)
            sigmaRestricted := by
        rw [← InfinitePlace.mk_embedding w,
          InfinitePlace.mem_stabilizer_mk_iff] at hSigmaRestrictedMem
        exact
          hSigmaRestrictedMem.resolve_left
            hSigmaRestrictedNe
      have hSigmaEq :
          sigmaRestricted = sigmaLower :=
        hSigmaRestrictedAtW.ext hSigmaLower
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hUpperUnramified, dite_eq_right hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsignUpper hsignLower hsignLower
      · exact map_one _
      · exact (hsignLower ((hSign x).symm.trans hsignUpper)).elim
      · exact (hsignUpper ((hSign x).trans hsignLower)).elim
      · simpa [sigmaRestricted, sigmaUpper, sigmaLower] using hSigmaEq

omit [NumberField K] [NumberField L] in

theorem chosenInfinitePlaceArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsAbelianGalois K E]
    (v : InfinitePlace K) :
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  let wL :=
    chosenInfinitePlaceAbove
      (L := L) v
  let wE := wL.comap (algebraMap E L)
  have hwL :
      wL.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  have hwE :
      wE.comap (algebraMap K E) = v := by
    dsimp only [wE]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K E L, hwL]
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v wE hwE :=
      infinitePlaceArtinMonoidHomOfPlace_restrict_tower
        (K := K) (L := L) (E := E)
        v wL hwL hwE
    _ = chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v :=
      infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := E) v wE
        (chosenInfinitePlaceAbove
          (L := E) v)
        hwE
        (chosenInfinitePlaceAbove_comap
          (L := E) v)

omit [NumberField L] in

theorem chosenInfinitePlaceArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (W : InfinitePlace K') :
    let v := infinitePlaceBelow (K := K) W
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  let v := infinitePlaceBelow (K := K) W
  let w' :=
    chosenInfinitePlaceAbove
      (L := L') W
  let w := w'.comap (algebraMap L L')
  have hW :
      W.comap (algebraMap K K') = v := rfl
  have hw' :
      w'.comap (algebraMap K' L') = W :=
    chosenInfinitePlaceAbove_comap
      (L := L') W
  have hw :
      w.comap (algebraMap K L) = v := by
    dsimp only [w]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K L L',
      IsScalarTower.algebraMap_eq K K' L',
      InfinitePlace.comap_comp, hw', hW]
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  calc
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) :=
      infinitePlaceArtinMonoidHomOfPlace_norm_restriction
        (K := K) (L := L) v W w' hW hw'
    _ =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) := by
      rw [chosenInfinitePlaceArtinMonoidHom]
      rw [infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := L) v w
        (chosenInfinitePlaceAbove
          (L := L) v)
        hw
        (chosenInfinitePlaceAbove_comap
          (L := L) v)]

end AbelianTower

section Galois

variable [IsGalois K L]

omit [NumberField K] [NumberField L] in

theorem chosenInfinitePlaceArtinMonoidHom_continuous
    (v : InfinitePlace K) :
    Continuous
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v) := by
  classical
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    exact continuous_const
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← chosenInfinitePlaceAbove_comap (L := L) v]
      exact hRamified.isReal
    let e : v.Completionˣ ≃ₜ* ℝˣ :=
      Units.mapContinuousMulEquiv
        (RayClass.realCompletionContinuousMulEquiv v hvReal)
    let signToGalois : ℤˣ → (L ≃ₐ[K] L) :=
      fun u =>
        if u = 1 then 1
        else
          ramifiedInfinitePlaceConjugation
            (K := K)
            (chosenInfinitePlaceAbove (L := L) v)
            hUnramified'
    have hSignToGalois : Continuous signToGalois :=
      continuous_of_discreteTopology
    have hMap :
        Continuous fun x : v.Completionˣ =>
          Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x := by
      change Continuous e
      exact e.continuous_toFun
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    change
      Continuous fun x : v.Completionˣ =>
        signToGalois
          (LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv x))
    exact hSignToGalois.comp
      (LocalClassFieldTheory.realUnitsSign_continuous.comp hMap)

omit [NumberField K] [NumberField L] in

theorem chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
    (v : InfinitePlace K) (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1 := by
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eu : v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv e.toMulEquiv
  have hx' : 0 < (eu x : ℝ) := by
    simpa [eu, e] using hx
  have hsign :
      LocalClassFieldTheory.realUnitsSign (eu x) = 1 :=
    MonoidHom.mem_ker.mp
      ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff
        (eu x)).2 hx')
  have hsign' :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x) = 1 := by
    simpa [eu, e] using hsign
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    rfl
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    simp only [MonoidHom.comp_apply]
    change
      (if
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv x) =
            1 then
        1
      else _) =
        1
    rw [hsign']
    simp

theorem chosenInfinitePlaceArtinMonoidHom_ker
    (v : InfinitePlace K) :
    MonoidHom.ker
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  by_cases hUnramified : w.IsUnramified K
  · have hDegree :
        Module.finrank v.Completion w.Completion = 1 :=
      InfinitePlace.IsUnramified.finrank_eq_one v hUnramified
    have hNormTop :
        localNormSubgroup
          v.Completion w.Completion = ⊤ := by
      apply top_unique
      intro x _
      refine
        ⟨Units.map
            (algebraMap
              v.Completion w.Completion).toMonoidHom x,
          ?_⟩
      apply Units.ext
      change
        Algebra.norm v.Completion
            (algebraMap v.Completion w.Completion
              (x : v.Completion)) =
          (x : v.Completion)
      rw [Algebra.norm_algebraMap, hDegree, pow_one]
    rw [hNormTop, MonoidHom.ker_eq_top_iff]
    have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let σ :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hRamified
    have hσ :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified
    have hσsq : σ * σ = 1 := by
      exact
        ramifiedInfinitePlaceConjugation_sq
          (K := K) w hRamified
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1 else σ
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp
          · simp [hσsq] }
    have hσne : σ ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hσ).2
        (InfinitePlace.isComplex_iff.mp
          hRamified.isComplex)
    have hSignInjective :
        Function.Injective signToGalois := by
      intro x y hxy
      rcases Int.units_eq_one_or x with rfl | rfl
      · rcases Int.units_eq_one_or y with rfl | rfl
        · rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy.symm
      · rcases Int.units_eq_one_or y with rfl | rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy
        · rfl
    let eRealField :
        v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv eRealField.toMulEquiv
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eComplexField :
        w.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex
        hwComplex
    let eComplexUnits :
        w.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eComplexField.toMulEquiv
    let :
        NumberField.ComplexEmbedding.LiesOver
          (InfinitePlace.Completion.extensionEmbedding w)
          (InfinitePlace.Completion.extensionEmbedding v) :=
      InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
        w hvReal
    have hCompletionCompatible :
        RingHom.comp (algebraMap ℝ ℂ) eRealField =
          RingHom.comp eComplexField
            (algebraMap v.Completion w.Completion) := by
      ext x
      simp [eRealField, eComplexField]
    have hCompletionCompatibleSymm :=
      LocalClassFieldTheory.ringEquiv_compat_symm
        eRealField eComplexField hCompletionCompatible
    have hRealComplexNormTransport :
        (localNormSubgroup ℝ ℂ).map
            completionUnitsEquivRealUnits.symm.toMonoidHom =
          localNormSubgroup
            v.Completion w.Completion := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨eComplexUnits.symm z, ?_⟩
        simpa [completionUnitsEquivRealUnits,
          eComplexUnits] using
          (LocalClassFieldTheory.normUnits_map_ringEquiv
            eRealField.symm eComplexField.symm
            hCompletionCompatibleSymm z).symm
      · rintro ⟨z, rfl⟩
        refine
          ⟨normUnits ℝ ℂ (eComplexUnits z),
            ⟨eComplexUnits z, rfl⟩, ?_⟩
        have hInverse :
            Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z) = z := by
          change
            (Units.mapEquiv eComplexField.toMulEquiv).symm
                (eComplexUnits z) = z
          change eComplexUnits.symm (eComplexUnits z) = z
          exact eComplexUnits.symm_apply_apply z
        calc
          completionUnitsEquivRealUnits.symm
              (normUnits ℝ ℂ (eComplexUnits z)) =
            normUnits v.Completion w.Completion
              (Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z)) := by
              simpa [completionUnitsEquivRealUnits] using
                LocalClassFieldTheory.normUnits_map_ringEquiv
                  eRealField.symm eComplexField.symm
                  hCompletionCompatibleSymm
                  (eComplexUnits z)
          _ = normUnits v.Completion w.Completion z := by
            rw [hInverse]
    simp only [chosenInfinitePlaceArtinMonoidHom,
      infinitePlaceArtinMonoidHomOfPlace,
      w, hUnramified]
    change
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
        localNormSubgroup
          v.Completion w.Completion
    calc
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
          MonoidHom.ker
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom) :=
        MonoidHom.ker_comp_of_injective _ _ hSignInjective
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (MonoidHom.ker LocalClassFieldTheory.realUnitsSign) :=
        MonoidHom.ker_comp_mulEquiv
          LocalClassFieldTheory.realUnitsSign
          completionUnitsEquivRealUnits
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (localNormSubgroup ℝ ℂ) := by
        rw [LocalClassFieldTheory.realUnitsSign_ker_eq_complexNormSubgroup]
      _ = localNormSubgroup v.Completion w.Completion :=
        hRealComplexNormTransport

end Galois

variable [IsAbelianGalois K L]

noncomputable def infinitePlaceGlobalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) :=
  ∏ v : InfinitePlace K,
    (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v).comp
      (IdeleGroup.infiniteComponent v)

omit [NumberField L] in

theorem infinitePlaceGlobalArtinMonoidHom_continuous :
    Continuous
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)) := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.coe_finsetProd]
  have hprod :
      (∏ v : InfinitePlace K,
        ⇑((chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v).comp
          (IdeleGroup.infiniteComponent v))) =
        fun a : IdeleGroup K =>
          ∏ v : InfinitePlace K,
            chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.infiniteComponent v a) := by
    funext a
    simp only [Finset.prod_apply, MonoidHom.comp_apply]
  rw [hprod]
  apply continuous_finsetProd Finset.univ
  intro v _
  exact
    (chosenInfinitePlaceArtinMonoidHom_continuous
      (K := K) (L := L) v).comp
        (IdeleGroup.infiniteComponentContinuous v).continuous

omit [NumberField L] in

theorem infinitePlaceGlobalArtinMonoidHom_norm_eq_prod
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : InfinitePlace M,
        W.1.LiesOver
          (infinitePlaceBelow (K := K) W).1 :=
      fun _ => ⟨rfl⟩
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ W : InfinitePlace M,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            (infinitePlaceBelow
              (K := K) W).Completion
            W.Completion
            (IdeleGroup.infiniteComponent W a)) := by
  classical
  let : ∀ W : InfinitePlace M,
      W.1.LiesOver
        (infinitePlaceBelow (K := K) W).1 :=
    fun _ => ⟨rfl⟩
  let factor : InfinitePlace M → (L ≃ₐ[K] L) :=
    fun W =>
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (LocalFieldTheory.normUnits
          (infinitePlaceBelow
            (K := K) W).Completion
          W.Completion
          (IdeleGroup.infiniteComponent W a))
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  change
    (∏ v : InfinitePlace K,
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.infiniteComponent v
          (IdeleGroup.norm K M a))) =
      ∏ W : InfinitePlace M, factor W
  calc
    (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.norm K M a))) =
        ∏ v : InfinitePlace K,
          ∏ W ∈ Finset.univ with
              infinitePlaceBelow (K := K) W = v,
            factor W := by
      apply Finset.prod_congr rfl
      intro v _
      let vK := v.1
      let hvK : vK.IsNontrivial := v.isNontrivial
      let eAbove :=
        infinitePlaceAboveEquivExtension
          (K := K) (L := M) v
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      let : Fintype {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v} :=
        Fintype.ofEquiv
          (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK M)
          eAbove.symm
      let : ∀ W : {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v},
          W.1.1.LiesOver v.1 :=
        fun W =>
          ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
      rw [IdeleGroup.infiniteComponent_norm_eq_prod]
      rw [map_prod]
      symm
      rw [Finset.prod_subtype
        (p := fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (s := Finset.univ.filter fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (by intro W; simp)]
      apply Finset.prod_congr rfl
      intro W _
      rcases W with ⟨W, rfl⟩
      rfl
    _ = ∏ W : InfinitePlace M, factor W :=
      Finset.prod_fiberwise
        Finset.univ
        (infinitePlaceBelow (K := K))
        factor

omit [NumberField L] in

theorem infinitePlaceGlobalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceGlobalArtinMonoidHom
          (K := K') (L := L')) =
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  let : ∀ W : InfinitePlace K',
      W.1.LiesOver
        (infinitePlaceBelow
          (K := K) W).1 :=
    fun _ => ⟨rfl⟩
  change
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
      (infinitePlaceGlobalArtinMonoidHom
        (K := K') (L := L') a) =
      infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K K' a)
  rw [infinitePlaceGlobalArtinMonoidHom_norm_eq_prod]
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro W _
  exact
    DFunLike.congr_fun
      (chosenInfinitePlaceArtinMonoidHom_norm_restriction
        (K := K) (L := L) W)
      (IdeleGroup.infiniteComponent W a)

omit [NumberField L] in

@[simp]
theorem infinitePlaceGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
  1 := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  apply Finset.prod_eq_one
  intro w _
  change
    chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) w
      (IdeleGroup.infiniteComponent w
        (finitePlaceIdele v x)) =
      1
  have hcomponent :
      IdeleGroup.infiniteComponent w
          (finitePlaceIdele v x) =
        (1 : w.Completionˣ) :=
    finitePlaceIdele_infiniteComponent v w x
  rw [hcomponent]
  exact map_one _

end Reciprocity
end GlobalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.SimpleExtension
section
noncomputable section

namespace KummerTheory

variable (K : Type) [Field K]

noncomputable def chosenSimpleKummerRoot
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    SeparableClosure K :=
  Classical.choose
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))

theorem chosenSimpleKummerRoot_mem
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRoot K n hnK b ∈
      kummerRootSet (K := K) (Omega := SeparableClosure K) n
        (maximalKummerSubgroup K n).1 :=
  (Classical.choose_spec
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))).1

theorem chosenSimpleKummerRoot_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRoot K n hnK b ^ (n : ℕ) =
      algebraMap K (SeparableClosure K) (b : K) :=
  (Classical.choose_spec
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))).2

def chosenSimpleKummerExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K {chosenSimpleKummerRoot K n hnK b}

theorem chosenSimpleKummerExtension_le_maximalKummerExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerExtension K n hnK b ≤
      kummerRadicalExtension
        (K := K) (Omega := SeparableClosure K) n
          (maximalKummerSubgroup K n).1 := by
  rw [chosenSimpleKummerExtension]
  apply IntermediateField.adjoin_le_iff.mpr
  intro beta hbeta
  have hbeta' : beta = chosenSimpleKummerRoot K n hnK b :=
    Set.mem_singleton_iff.mp hbeta
  subst beta
  rw [kummerRadicalExtension]
  exact IntermediateField.subset_adjoin K _
    (chosenSimpleKummerRoot_mem K n hnK b)

noncomputable def chosenSimpleKummerRootUnit
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    (chosenSimpleKummerExtension K n hnK b)ˣ :=
  Units.mk0
    ⟨chosenSimpleKummerRoot K n hnK b,
      IntermediateField.subset_adjoin K
        {chosenSimpleKummerRoot K n hnK b}
        (Set.mem_singleton (chosenSimpleKummerRoot K n hnK b))⟩
    (by
      intro hzero
      apply kummerRootSet_ne_zero
        (K := K) (Omega := SeparableClosure K) n
        (maximalKummerSubgroup K n).1
        (chosenSimpleKummerRoot_mem K n hnK b)
      exact congrArg Subtype.val hzero)

@[simp]
theorem chosenSimpleKummerRootUnit_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRootUnit K n hnK b ^ (n : ℕ) =
      Units.map
        (algebraMap K (chosenSimpleKummerExtension K n hnK b)).toMonoidHom b := by
  apply Units.ext
  apply Subtype.ext
  exact chosenSimpleKummerRoot_pow K n hnK b

theorem chosenSimpleKummerExtension_adjoin_root_eq_top
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    let E := chosenSimpleKummerExtension K n hnK b
    IntermediateField.adjoin K
      {((chosenSimpleKummerRootUnit K n hnK b : Eˣ) : E)} = ⊤ := by
  let E := chosenSimpleKummerExtension K n hnK b
  let beta : E := (chosenSimpleKummerRootUnit K n hnK b : Eˣ)
  let R : IntermediateField K E :=
    IntermediateField.adjoin K {beta}
  change R = ⊤
  apply top_unique
  intro x _
  have hall : ∀ y : SeparableClosure K, ∀ hy : y ∈ E,
      (⟨y, hy⟩ : E) ∈ R := by
    intro y hy
    change y ∈ IntermediateField.adjoin K
      {chosenSimpleKummerRoot K n hnK b} at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
        have hy' : y = chosenSimpleKummerRoot K n hnK b :=
          Set.mem_singleton_iff.mp hy
        subst y
        apply IntermediateField.subset_adjoin K
        rw [Set.mem_singleton_iff]
        apply Subtype.ext
        rfl
    | algebraMap a => exact R.algebraMap_mem a
    | add x y hx hy ihx ihy => exact R.add_mem ihx ihy
    | inv x hx ihx => exact R.inv_mem ihx
    | mul x y hx hy ihx ihy => exact R.mul_mem ihx ihy
  exact hall x.1 x.property

theorem chosenSimpleKummerExtension_finiteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    FiniteDimensional K (chosenSimpleKummerExtension K n hnK b) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  have hx' : x = chosenSimpleKummerRoot K n hnK b :=
    Set.mem_singleton_iff.mp hx
  subst x
  apply IsIntegral.of_pow n.pos
  rw [chosenSimpleKummerRoot_pow K n hnK b]
  exact isIntegral_algebraMap

theorem chosenSimpleKummerExtension_isAbelianGalois
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    IsAbelianGalois K (chosenSimpleKummerExtension K n hnK b) := by
  classical
  let Delta := maximalKummerSubgroup K n
  let beta := chosenSimpleKummerRoot K n hnK b
  let T : Finset (SeparableClosure K) := {beta}
  have hT : (T : Set (SeparableClosure K)) ⊆
      kummerRootSet (K := K) (Omega := SeparableClosure K) n Delta.1 := by
    intro x hx
    have hx' : x = beta := by simpa [T] using hx
    subst x
    simpa [Delta, beta] using chosenSimpleKummerRoot_mem K n hnK b
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := SeparableClosure K) n Delta T hT
  have hAbelian : IsAbelianGalois K
      (kummerRadicalExtension
        (K := K) (Omega := SeparableClosure K) n Delta0.1) :=
    kummerRadicalExtension_isAbelianGalois
      (K := K) (Omega := SeparableClosure K) n hmu Delta0.1
  have hfield := kummerRadicalExtension_admissibleFiniteSupport_eq
    (K := K) (Omega := SeparableClosure K) n Delta T hT hmu
  rw [hfield] at hAbelian
  change IsAbelianGalois K
    (IntermediateField.adjoin K (T : Set (SeparableClosure K))) at hAbelian
  have hTset : (T : Set (SeparableClosure K)) =
      {chosenSimpleKummerRoot K n hnK b} := by
    ext x
    simp [T, beta]
  rw [hTset] at hAbelian
  exact hAbelian

theorem chosenSimpleKummer_rootQuotient_mem
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    rootQuotient
        (K := K) (L := chosenSimpleKummerExtension K n hnK b)
        (chosenSimpleKummerRootUnit K n hnK b) sigma ∈
      nthRootsSubgroup (chosenSimpleKummerExtension K n hnK b) (n : ℕ) := by
  apply rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
  intro tau
  rw [chosenSimpleKummerRootUnit_pow K n hnK b]
  exact RadicalDatum.smul_algebraMap_unit
    (K := K) (L := chosenSimpleKummerExtension K n hnK b) tau b

noncomputable def chosenSimpleKummerRootCharacter
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Gal((chosenSimpleKummerExtension K n hnK b)/K) →*
      nthRootsSubgroup (chosenSimpleKummerExtension K n hnK b) (n : ℕ) :=
  let E := chosenSimpleKummerExtension K n hnK b
  let : MulDistribMulAction Gal(E/K) Eˣ :=
    AlgEquiv.instMulDistribMulActionUnits
  let D :=
    chosenFiniteKummerRadicalDatum (K := K) (L := E) n
  let delta : D.carrier :=
    ⟨b, chosenSimpleKummerRootUnit K n hnK b,
      chosenSimpleKummerRootUnit_pow K n hnK b⟩
  let hfixed :
      ∀ sigma : Gal(E/K), ∀ u : Eˣ,
        u ^ (n : ℕ) = 1 →
          Units.map sigma.toMonoidHom u = u :=
    nthRootsOfUnity_fixed (K := K) (L := E) n
      (nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := E) n hmu)
  D.rootCharacterToMuWithoutSection delta hfixed

@[simp]
theorem chosenSimpleKummerRootCharacter_apply
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    chosenSimpleKummerRootCharacter K n hnK hmu b sigma =
      ⟨rootQuotient
          (K := K) (L := chosenSimpleKummerExtension K n hnK b)
          (chosenSimpleKummerRootUnit K n hnK b) sigma,
        chosenSimpleKummer_rootQuotient_mem K n hnK b sigma⟩ := by
  let E := chosenSimpleKummerExtension K n hnK b
  let _ : MulDistribMulAction Gal(E/K) Eˣ :=
    AlgEquiv.instMulDistribMulActionUnits
  let D :=
    chosenFiniteKummerRadicalDatum (K := K) (L := E) n
  let delta : D.carrier :=
    ⟨b, chosenSimpleKummerRootUnit K n hnK b,
      chosenSimpleKummerRootUnit_pow K n hnK b⟩
  let hfixed :
      ∀ tau : Gal(E/K), ∀ u : Eˣ,
        u ^ (n : ℕ) = 1 →
          Units.map tau.toMonoidHom u = u :=
    nthRootsOfUnity_fixed (K := K) (L := E) n
      (nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := E) n hmu)
  apply Subtype.ext
  change
    D.rootCharacter delta hfixed sigma =
      rootQuotient
        (K := K) (L := E)
        (chosenSimpleKummerRootUnit K n hnK b) sigma
  exact
    (D.rootCharacter_eq_of_same_pow hfixed delta
      (chosenSimpleKummerRootUnit_pow K n hnK b) sigma).symm

theorem chosenSimpleKummerRootQuotient_eq_one_iff
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    rootQuotient
        (K := K) (L := chosenSimpleKummerExtension K n hnK b)
        (chosenSimpleKummerRootUnit K n hnK b) sigma = 1 ↔
      sigma = 1 := by
  constructor
  · intro hquot
    have hfix := (rootQuotient_eq_one_iff
      (K := K) (L := chosenSimpleKummerExtension K n hnK b)
      (chosenSimpleKummerRootUnit K n hnK b) sigma).1 hquot
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext K
    intro beta hbeta
    have hbeta' : beta = chosenSimpleKummerRoot K n hnK b :=
      Set.mem_singleton_iff.mp hbeta
    subst beta
    have hval := congrArg Units.val hfix
    change
      sigma
          (chosenSimpleKummerRootUnit K n hnK b :
            chosenSimpleKummerExtension K n hnK b) =
        (1 : Gal((chosenSimpleKummerExtension K n hnK b)/K))
          (chosenSimpleKummerRootUnit K n hnK b :
            chosenSimpleKummerExtension K n hnK b)
    exact hval
  · rintro rfl
    exact rootQuotient_one
      (K := K) (L := chosenSimpleKummerExtension K n hnK b)
      (chosenSimpleKummerRootUnit K n hnK b)

theorem chosenSimpleKummerRootCharacter_injective
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Function.Injective
      (chosenSimpleKummerRootCharacter K n hnK hmu b) := by
  intro sigma tau hst
  apply div_eq_one.mp
  apply
    (chosenSimpleKummerRootQuotient_eq_one_iff
      K n hnK b (sigma / tau)).1
  have hchar :
      chosenSimpleKummerRootCharacter K n hnK hmu b (sigma / tau) = 1 := by
    rw [map_div, hst]
    exact div_self' _
  rw [chosenSimpleKummerRootCharacter_apply K n hnK hmu b] at hchar
  exact congrArg Subtype.val hchar

theorem chosenSimpleKummerExtension_isCyclic
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    IsCyclic Gal((chosenSimpleKummerExtension K n hnK b)/K) := by
  let : IsAbelianGalois K (chosenSimpleKummerExtension K n hnK b) :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact
    isCyclic_of_injective
      (chosenSimpleKummerRootCharacter K n hnK hmu b)
      (chosenSimpleKummerRootCharacter_injective K n hnK hmu b)

theorem chosenSimpleKummerExtension_galois_pow_eq_one
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    sigma ^ (n : ℕ) = 1 := by
  apply chosenSimpleKummerRootCharacter_injective K n hnK hmu b
  rw [map_pow, map_one]
  apply Subtype.ext
  exact (chosenSimpleKummerRootCharacter K n hnK hmu b sigma).property

end KummerTheory
end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UniformizerPrincipalQuotient
section
open scoped ValuativeRel

namespace LocalFieldTheory

open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

private theorem integerUnitsToFieldUnits_injective
    (L : Type*) [Field L] [ValuativeRel L] :
    Function.Injective (integerUnitsToFieldUnits L) := by
  intro x y hxy
  ext
  exact congrArg (fun z : Lˣ => (z : L)) hxy

theorem uniformizerUnitFactor_one
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi 1 = 1 := by
  apply integerUnitsToFieldUnits_injective K
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_one]
  simp

theorem uniformizerUnitFactor_mul
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (x y : Kˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi (x * y) =
      LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x *
        LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi y := by
  apply integerUnitsToFieldUnits_injective K
  rw [map_mul]
  simp only [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_mul, zpow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem uniformizerUnitFactor_integerUnit
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (u : 𝒪[K]ˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
        (integerUnitsToFieldUnits K u) = u := by
  apply integerUnitsToFieldUnits_injective K
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  have hv : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul (integerUnitsToFieldUnits K u)) = 0 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply]
    exact v_integerUnitsToFieldUnits K u
  rw [hv]
  simp

noncomputable def fieldUnitsToIntegerUnitsPrincipalQuotientHom
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) : Kˣ →* IntegerUnitsPrincipalQuot K n where
  toFun x := integerUnitsPrincipalQuotMk K n
    (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x)
  map_one' := by rw [uniformizerUnitFactor_one]; exact map_one _
  map_mul' x y := by
    rw [uniformizerUnitFactor_mul]
    exact map_mul _ _ _

theorem fieldUnitsToIntegerUnitsPrincipalQuotientHom_surjective
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    Function.Surjective (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n) := by
  intro q
  obtain ⟨u, rfl⟩ := integerUnitsPrincipalQuotMk_surjective K n q
  refine ⟨integerUnitsToFieldUnits K u, ?_⟩
  change integerUnitsPrincipalQuotMk K n
      (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
        (integerUnitsToFieldUnits K u)) = integerUnitsPrincipalQuotMk K n u
  rw [uniformizerUnitFactor_integerUnit]

theorem fieldUnitsToIntegerUnitsPrincipalQuotientHom_ker
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    MonoidHom.ker (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n) =
      uniformizerPrincipalSubgroup K pi 1 n := by
  apply le_antisymm
  · intro x hx
    have hfactor : LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x ∈
        principalUnits K n := by
      rw [← integerUnitsPrincipalQuotMk_ker K n]
      exact hx
    rw [← LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor_mul_uniformizer_zpow
      K pi hpi x]
    apply (uniformizerPrincipalSubgroup K pi 1 n).mul_mem
    · exact (show fieldPrincipalUnits K n ≤
          uniformizerPrincipalSubgroup K pi 1 n from le_sup_right)
        ⟨IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x,
          hfactor, rfl⟩
    · exact (show Subgroup.zpowers (pi ^ 1) ≤
          uniformizerPrincipalSubgroup K pi 1 n from le_sup_left)
        (by
          rw [pow_one]
          exact (Subgroup.zpowers pi).zpow_mem
            (Subgroup.mem_zpowers pi)
            (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)))
  · apply sup_le
    · rw [Subgroup.zpowers_le]
      change fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n (pi ^ 1) = 1
      rw [pow_one]
      change integerUnitsPrincipalQuotMk K n
        (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi pi) = 1
      have hfactor : LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi pi = 1 := by
        apply integerUnitsToFieldUnits_injective K
        rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor,
          hpi]
        simp
      rw [hfactor]
      exact map_one _
    · rintro x ⟨u, hu, rfl⟩
      change integerUnitsPrincipalQuotMk K n
        (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
          (integerUnitsToFieldUnits K u)) = 1
      rw [uniformizerUnitFactor_integerUnit]
      exact (QuotientGroup.eq_one_iff u).2 hu

noncomputable def uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    Kˣ ⧸ uniformizerPrincipalSubgroup K pi 1 n ≃*
      IntegerUnitsPrincipalQuot K n :=
  (QuotientGroup.quotientMulEquivOfEq
    (fieldUnitsToIntegerUnitsPrincipalQuotientHom_ker K pi hpi n).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n)
        (fieldUnitsToIntegerUnitsPrincipalQuotientHom_surjective K pi hpi n))

end LocalFieldTheory
end


-- ClassFieldTheory.GlobalClassFieldTheory.Cohomology.CofinitelySplitFiniteExtension
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Cohomology

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

theorem finrank_eq_one_of_finite_nonSplittingPlaces
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    Module.finrank K L = 1 := by
  let M := finiteNormalClosure K L
  let : NumberField M :=
    finiteNormalClosure_numberField K L
  let : IsGalois K M :=
    finiteNormalClosure_isGalois K L
  have hfiniteM :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletely
          (K := K) (L := M) v}.Finite := by
    simpa only [M] using
      finite_nonSplittingPlaces_normalClosure_of_original
        K L hfinite
  have hdegreeM : Module.finrank K M = 1 := by
    by_contra hne
    have hgt : 1 < Module.finrank K M := by
      have hpos : 0 < Module.finrank K M :=
        Module.finrank_pos
      omega
    let K' :=
      primeOrderFixedField
        (K := K) (L := M) hgt
    let p :=
      fixedFieldPrime
        (K := K) (L := M) hgt
    have hp : p.Prime := by
      simpa only [p] using
        fixedFieldPrime_prime
          (K := K) (L := M) hgt
    have hrelativeDegree :
        Module.finrank K' M = p := by
      simpa only [K', p] using
        primeOrderFixedField_finrank
          (K := K) (L := M) hgt
    have hrelativeNontrivial :
        1 < Module.finrank K' M := by
      rw [hrelativeDegree]
      exact hp.one_lt
    have hcard :
        Nat.card (M ≃ₐ[K'] M) = p ^ 1 := by
      calc
        Nat.card (M ≃ₐ[K'] M) = p := by
          simpa only [K', p] using
            primeOrderFixedField_card_aut
              (K := K) (L := M) hgt
        _ = p ^ 1 := by simp
    have hinfinite :
        Set.Infinite
          {v : HeightOneSpectrum (𝓞 K') |
            finitePlaceDecompositionGroup
                (K := K') (L := M) v = ⊤} :=
      cyclic_prime_power_infinite_fullDecompositionPlaces
        (K := K') (L := M)
        hp (by omega) hcard
    have hfiniteRelative :
        {v : HeightOneSpectrum (𝓞 K') |
          ¬ FinitePlaceSplitsCompletely
            (K := K') (L := M) v}.Finite :=
      finite_nonsplittingPlaces_over_intermediate
        (K := K) (M := K') (L := M) hfiniteM
    apply hinfinite
    apply hfiniteRelative.subset
    intro v hv
    exact
      finitePlace_not_splitsCompletely_of_decompositionGroup_eq_top
        (K := K') (L := M)
        hrelativeNontrivial v hv
  have hle :
      Module.finrank K L ≤ Module.finrank K M := by
    simpa only [M] using finrank_le_finiteNormalClosure K L
  have hpos : 0 < Module.finrank K L :=
    Module.finrank_pos
  omega

noncomputable def algEquivBaseOfFiniteNonSplittingPlaces
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    L ≃ₐ[K] K :=
  algEquivBaseOfFinrankEqOne K L
    (finrank_eq_one_of_finite_nonSplittingPlaces K L hfinite)

end Cohomology
end GlobalClassFieldTheory
end
end


-- ValuedFieldTheory.LocalField.Padic.PrincipalUnits
section
noncomputable section

open scoped ValuativeRel WithZero

namespace LocalFieldTheory.Padic

open LocalFieldTheory
open ValuationTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (p : ℕ) [Fact p.Prime]

noncomputable def integerRingEquivPadicInt :
    𝒪[ℚ_[p]] ≃+* ℤ_[p] where
  toFun x := ⟨x, (integer_mem_iff_norm_le_one p x).1 x.property⟩
  invFun x := ⟨x, (integer_mem_iff_norm_le_one p x).2 x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem integerRingEquivPadicInt_coe (x : 𝒪[ℚ_[p]]) :
    ((integerRingEquivPadicInt p x : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p]) := rfl

noncomputable def integerRingEquivPadicDVRValuationSubring :
    𝒪[ℚ_[p]] ≃+*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring :=
  (integerRingEquivPadicInt p).trans
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p)

@[simp] theorem integerRingEquivPadicDVRValuationSubring_coe
    (x : 𝒪[ℚ_[p]]) :
    ((integerRingEquivPadicDVRValuationSubring p x :
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring) :
      ℚ_[p]) = (x : ℚ_[p]) := by
  rfl

theorem unitsMapEquiv_mem_higherPrincipalUnitGroup_iff
    (n : ℕ) (u : 𝒪[ℚ_[p]]ˣ) :
    Units.mapEquiv (integerRingEquivPadicDVRValuationSubring p).toMulEquiv u ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n ↔
      u ∈ principalUnits ℚ_[p] n := by
  rw [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff,
    mem_principalUnits_iff]
  change integerRingEquivPadicDVRValuationSubring p
      ((u : 𝒪[ℚ_[p]]) - 1) ∈
        IsLocalRing.maximalIdeal
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring ^ n ↔
    (u : 𝒪[ℚ_[p]]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] ^ n
  exact ringEquiv_mem_maximalIdeal_pow_iff
    (integerRingEquivPadicDVRValuationSubring p) n ((u : 𝒪[ℚ_[p]]) - 1)

theorem principalUnits_map_eq_higherPrincipalUnitGroup (n : ℕ) :
    (principalUnits ℚ_[p] n).map
        (Units.mapEquiv
          (integerRingEquivPadicDVRValuationSubring p).toMulEquiv).toMonoidHom =
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n := by
  let E := Units.mapEquiv
    (integerRingEquivPadicDVRValuationSubring p).toMulEquiv
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (unitsMapEquiv_mem_higherPrincipalUnitGroup_iff p n v).2 hv
  · intro hu
    refine ⟨E.symm u, ?_, ?_⟩
    · exact (unitsMapEquiv_mem_higherPrincipalUnitGroup_iff p n (E.symm u)).1
        (by simpa [E] using hu)
    · change E (E.symm u) = u
      exact E.apply_symm_apply u

noncomputable def integerUnitsPrincipalQuotEquivPadicDVR (n : ℕ) :
    IntegerUnitsPrincipalQuot ℚ_[p] n ≃*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubringˣ ⧸
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n :=
  QuotientGroup.congr _ _
    (Units.mapEquiv
      (integerRingEquivPadicDVRValuationSubring p).toMulEquiv)
    (principalUnits_map_eq_higherPrincipalUnitGroup p n)

noncomputable def padicDVRQuotientEquivZMod (n : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring ⧸
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).maximalIdeal ^ n ≃+*
      ZMod (p ^ n) := by
  let F := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let e : F.valuationSubring ≃+* ℤ_[p] :=
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p).symm
  have hmap : Ideal.map e.toRingHom (F.maximalIdeal ^ n) =
      Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) := by
    rw [ringEquiv_map_maximalIdeal_pow, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow]
  exact (Ideal.quotientEquiv (F.maximalIdeal ^ n)
      (Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p])) e hmap.symm).trans
    ((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow n).symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (ZMod.ringHom_surjective (PadicInt.toZModPow n))))

theorem nat_card_integerUnitsPrincipalQuot_padic_succ (k : ℕ) :
    Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) =
      (p - 1) * p ^ k := by
  let F := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let : Finite F.residueField :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p
  calc
    Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) =
        Nat.card (F.valuationSubringˣ ⧸ LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1)) :=
      Nat.card_congr (integerUnitsPrincipalQuotEquivPadicDVR p (k + 1)).toEquiv
    _ = Nat.card ((F.valuationSubring ⧸ F.maximalIdeal ^ (k + 1))ˣ) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.card_unitsModHigherPrincipalUnitGroup_eq_quotientUnits
        F (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    _ = Nat.card (ZMod (p ^ (k + 1)))ˣ :=
      Nat.card_congr
        (Units.mapEquiv (padicDVRQuotientEquivZMod p (k + 1)).toMulEquiv).toEquiv
    _ = Nat.totient (p ^ (k + 1)) := by
      rw [← Fintype.card_eq_nat_card, ZMod.card_units_eq_totient]
    _ = (p - 1) * p ^ k := by
      rw [Nat.totient_prime_pow (Fact.out : Nat.Prime p) (Nat.succ_pos k)]
      simp [Nat.mul_comm]

noncomputable def padicPrimeUnit : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)

noncomputable def padicPrimeInteger : 𝒪[ℚ_[p]] :=
  (integerRingEquivPadicInt p).symm (p : ℤ_[p])

@[simp] theorem padicPrimeInteger_coe :
    ((padicPrimeInteger p : 𝒪[ℚ_[p]]) : ℚ_[p]) = (p : ℚ_[p]) := rfl

theorem padicPrimeInteger_irreducible :
    Irreducible (padicPrimeInteger p) := by
  exact (MulEquiv.irreducible_iff
    (integerRingEquivPadicInt p).symm.toMulEquiv).2
      ((PadicInt.prime_p : Prime (p : ℤ_[p])).irreducible)

theorem valuationMap_padicPrimeUnit :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap ℚ_[p]
        (Additive.ofMul (padicPrimeUnit p)) = -1 := by
  simpa [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply] using
    (v_integerRingIrreducibleFieldUnit ℚ_[p]
      (padicPrimeInteger p) (padicPrimeInteger_irreducible p)
      (padicPrimeUnit p) rfl)

theorem valuationMap_padicPrimeUnit_inv :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap ℚ_[p]
        (Additive.ofMul (padicPrimeUnit p)⁻¹) = 1 := by
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_inv,
    valuationMap_padicPrimeUnit]
  norm_num

theorem nat_card_fieldUnitsUniformizerPrincipalQuot_padic_succ
    (k : ℕ) :
    Nat.card (ℚ_[p]ˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup ℚ_[p]
      (padicPrimeUnit p)⁻¹ 1 (k + 1)) = (p - 1) * p ^ k := by
  let := padicIsNonarchimedeanLocalField p
  calc
    Nat.card (ℚ_[p]ˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup ℚ_[p]
        (padicPrimeUnit p)⁻¹ 1 (k + 1)) =
        Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) :=
      Nat.card_congr
        (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient ℚ_[p]
          (padicPrimeUnit p)⁻¹
          (valuationMap_padicPrimeUnit_inv p) (k + 1)).toEquiv
    _ = (p - 1) * p ^ k :=
      nat_card_integerUnitsPrincipalQuot_padic_succ p k

theorem padicInt_exists_degree_root_of_mem_maximalIdeal_pow_succ
    (k : ℕ) (z : ℤ_[p])
    (hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ (k + 1)) :
    ∃ b : ℤ_[p],
      b ∈ IsLocalRing.maximalIdeal ℤ_[p] ∧
      ((p - 1) * p ^ k) • b = z := by
  have hpone : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hptwo : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpred_ne : p - 1 ≠ 0 := by omega
  have hp_not_dvd_pred : ¬ p ∣ p - 1 := by
    intro h
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) h
    omega
  have hvalpred : (p - 1 : ℤ_[p]).valuation = 0 := by
    have hvalNat : (((p - 1 : ℕ) : ℤ_[p])).valuation = 0 := by
      rw [LocalFieldTheory.DiscreteValuationField.padicInt_valuation_natCast,
        Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hp_not_dvd_pred]
    rw [Nat.cast_sub hpone, Nat.cast_one] at hvalNat
    exact hvalNat
  have hpred_qp_ne : (p - 1 : ℤ_[p]) ≠ 0 := by exact_mod_cast hpred_ne
  have hpred_unit : IsUnit (p - 1 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hpred_qp_ne,
      hvalpred]
    simp
  let u : ℤ_[p]ˣ := hpred_unit.unit
  have hu : (u : ℤ_[p]) = (p - 1 : ℤ_[p]) := hpred_unit.unit_spec
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  let b : ℤ_[p] := c * p * ((↑(u⁻¹) : ℤ_[p]))
  refine ⟨b, ?_, ?_⟩
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    refine ⟨c * (↑(u⁻¹) : ℤ_[p]), ?_⟩
    simp [b, mul_left_comm, mul_assoc]
  · simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hpone,
      Nat.cast_one, Nat.cast_pow]
    rw [← hu]
    simp [b, pow_succ, mul_comm, mul_left_comm, mul_assoc]

noncomputable instance padicDVR_residueField_finite :
    Finite (IsLocalRing.ResidueField
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring) := by
  simpa [LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF,
    ValuationTheory.DiscreteValuationField.CompleteDVF.residueField,
    ValuationTheory.DiscreteValuationField.CompleteDVF.valuationSubring,
    ValuationTheory.DiscreteValuationField.CompleteDVF.toDVF] using
      LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p

theorem padicDVR_residueCharacteristic :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic = p := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  let eO : ℤ_[p] ≃+* v.valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  let eRes : IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv eO).symm.trans
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntResidueFieldEquivZMod p)
  let : CharP (IsLocalRing.ResidueField v.valuationSubring) p :=
    charP_of_injective_ringHom (f := eRes.symm.toRingHom) eRes.symm.injective p
  change ringChar (IsLocalRing.ResidueField v.valuationSubring) = p
  exact ringChar.eq (IsLocalRing.ResidueField v.valuationSubring) p

theorem padicDVR_valuation_p :
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p (p : ℚ_[p]) =
      WithZero.exp (-1 : ℤ) := by
  change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
      (((p : ℤ_[p]) : ℚ_[p])) = WithZero.exp (-1 : ℤ)
  calc
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (((p : ℤ_[p]) : ℚ_[p])) =
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation (p : ℤ_[p]) := by
      simpa using
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_of_algebraMap
          (K := ℚ_[p]) (p : ℤ_[p])
    _ = WithZero.exp (-1 : ℤ) :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
        PadicInt.maximalIdeal_eq_span_p

theorem padicDVR_ramificationIndex_eq_one :
    LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) = 1 := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  have h := LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation_intCast v
  rw [padicDVR_residueCharacteristic p, padicDVR_valuation_p p] at h
  simp only [WithZero.log_exp, neg_neg] at h
  exact_mod_cast h

theorem padicDVR_logExp_level_one_of_odd (hp2 : p ≠ 2) :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) : ℚ) /
        (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic : ℚ) - 1) <
      (1 : ℚ) := by
  rw [padicDVR_ramificationIndex_eq_one p,
    padicDVR_residueCharacteristic p]
  have hp3 : 3 ≤ p := by
    have hp2le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  have hden : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp1 : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    linarith
  rw [div_lt_one hden]
  have hi : (1 : ℤ) < Int.subNatNat p 1 := by
    rw [Int.subNatNat_eq_coe]
    omega
  exact_mod_cast hi

theorem padicDVR_logExp_level_succ_of_odd
    (hp2 : p ≠ 2) (k : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) : ℚ) /
        (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic : ℚ) - 1) <
      (k + 1 : ℚ) := by
  apply lt_of_lt_of_le (padicDVR_logExp_level_one_of_odd p hp2)
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))

noncomputable def expLogMulEquivOfWithZeroValuation
    {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) (n : ℕ)
    (hlevel :
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    Multiplicative
        ((LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring) ≃*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v) n := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let P :=
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv
      v hv n hlevel
  refine
    { toFun := fun a => P a
      invFun := fun u => P.symm u
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · exact P.left_inv
  · exact P.right_inv
  · exact P.map_mul

theorem expLogMulEquivOfWithZeroValuation_fieldVal
    {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) (n : ℕ)
    (hlevel :
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ))
    (a : Multiplicative
      ((LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring)) :
    let F :=
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    let E := expLogMulEquivOfWithZeroValuation v hv n hlevel
    ((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
        F.valuationSubring) : K) =
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
        v (((a.toAdd : F.valuationSubring) : K))
          (fun m =>
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ :=
    (LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic
  let _ : Fact p.Prime := by
    dsimp [p]
    infer_instance
  simp only [expLogMulEquivOfWithZeroValuation]
  simp only [
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv,
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled,
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled]
  apply
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled
      (v := v) (p := p)
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v)
      n
  case hπval =>
    exact Classical.choose_spec
      (LocalFieldTheory.DiscreteValuationField.WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
        v hv)
  case hπ =>
    exact
      LocalFieldTheory.DiscreteValuationField.WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
        v _
        (Classical.choose_spec
          (LocalFieldTheory.DiscreteValuationField.WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
            v hv))
  case hlevel => exact hlevel
  case hnval =>
    intro m
    exact
      LocalFieldTheory.DiscreteValuationField.LocalField.valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  case hcomplete =>
    exact
      LocalFieldTheory.DiscreteValuationField.WithZeroValuationTopology.completeSpace_ofWithZeroValuation
        v

theorem padicDVR_higherPrincipalUnit_degree_is_power_odd
    (hp2 : p ≠ 2) (k : ℕ) :
    let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
    let F :=
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1),
      ∃ r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1,
        (r : F.valuationSubringˣ) ^ ((p - 1) * p ^ k) =
          (u : F.valuationSubringˣ) := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  let F :=
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  change ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1),
    ∃ r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1,
      (r : F.valuationSubringˣ) ^ ((p - 1) * p ^ k) =
        (u : F.valuationSubringˣ)
  have hv : Function.Surjective v :=
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_surjective ℚ_[p]
  let E1 := expLogMulEquivOfWithZeroValuation v hv 1
    (padicDVR_logExp_level_one_of_odd p hp2)
  let En := expLogMulEquivOfWithZeroValuation v hv (k + 1) (by
        simpa [Nat.cast_add, Nat.cast_one] using
          padicDVR_logExp_level_succ_of_odd p hp2 k)
  let eO : ℤ_[p] ≃+* F.valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  intro u
  let a : Multiplicative (F.maximalIdeal ^ (k + 1) : Ideal F.valuationSubring) :=
    En.symm u
  let z : ℤ_[p] := eO.symm (a.toAdd : F.valuationSubring)
  have hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ (k + 1) := by
    apply (ringEquiv_mem_maximalIdeal_pow_iff eO (k + 1) z).1
    simp [z]
  obtain ⟨b, hb, hdb⟩ :=
    padicInt_exists_degree_root_of_mem_maximalIdeal_pow_succ p k z hz
  have hbO : eO b ∈ F.maximalIdeal := by
    rw [← pow_one F.maximalIdeal]
    exact (ringEquiv_mem_maximalIdeal_pow_iff eO 1 b).2 (by simpa using hb)
  let b1 : (F.maximalIdeal ^ 1 : Ideal F.valuationSubring) :=
    ⟨eO b, by simpa using hbO⟩
  have hdbO : ((p - 1) * p ^ k) • (eO b) = (a.toAdd : F.valuationSubring) := by
    rw [← map_nsmul eO ((p - 1) * p ^ k) b, hdb]
    simp [z]
  let r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 := E1 (Multiplicative.ofAdd b1)
  refine ⟨r, ?_⟩
  have hua : En a = u := En.apply_symm_apply u
  have hrpow :
      r ^ ((p - 1) * p ^ k) =
        E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)) := by
    change E1 (Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k) =
      E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k))
    exact (map_pow E1 (Multiplicative.ofAdd b1) ((p - 1) * p ^ k)).symm
  change ((r ^ ((p - 1) * p ^ k) : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) :
      F.valuationSubringˣ) = (u : F.valuationSubringˣ)
  rw [hrpow, ← hua]
  apply Units.ext
  apply Subtype.ext
  have hleft := expLogMulEquivOfWithZeroValuation_fieldVal v hv 1
    (padicDVR_logExp_level_one_of_odd p hp2)
    ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k))
  have hright := expLogMulEquivOfWithZeroValuation_fieldVal v hv (k + 1)
    (by
      simpa [Nat.cast_add, Nat.cast_one] using
        padicDVR_logExp_level_succ_of_odd p hp2 k) a
  have hleft' :
      ((((E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)) :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) : F.valuationSubringˣ) :
          F.valuationSubring) : ℚ_[p]) =
        LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
          v ((((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)).toAdd :
            F.valuationSubring) : ℚ_[p])
            (fun m =>
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
    exact hleft
  have hright' :
      ((((En a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1)) : F.valuationSubringˣ) :
          F.valuationSubring) : ℚ_[p]) =
        LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
          v ((a.toAdd : F.valuationSubring) : ℚ_[p])
            (fun m =>
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
    exact hright
  rw [hleft', hright']
  congr 2

end LocalFieldTheory.Padic

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory
open scoped ValuativeRel

def SemilinearValuationCompatible
    (K K' : Type)
    [Field K] [ValuativeRel K]
    [Field K'] [ValuativeRel K']
    (eK : K ≃+* K') : Prop :=
  letI : Algebra K K' := eK.toRingHom.toAlgebra
  (ValuativeRel.valuation K).HasExtension
    (ValuativeRel.valuation K')

structure SemilinearBaseCompatible
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L') : Prop where

  commutes : ∀ x : K,
    eL (algebraMap K L x) =
      algebraMap K' L' (eK x)

noncomputable def semilinearGaloisGroupCongr
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    Gal(L / K) ≃* Gal(L' / K') := by
  let conjugate (σ : Gal(L / K)) :
      Gal(L' / K') :=
    AlgEquiv.ofRingEquiv
      (f := eL.symm.trans (σ.toRingEquiv.trans eL))
      (fun x => by
        change
          eL (σ (eL.symm (algebraMap K' L' x))) =
            algebraMap K' L' x
        have hpre :
            eL.symm (algebraMap K' L' x) =
              algebraMap K L (eK.symm x) := by
          apply eL.injective
          rw [eL.apply_symm_apply, hcomm, eK.apply_symm_apply]
        rw [hpre, σ.commutes, hcomm, eK.apply_symm_apply])
  let unconjugate (τ : Gal(L' / K')) :
      Gal(L / K) :=
    AlgEquiv.ofRingEquiv
      (f := eL.trans (τ.toRingEquiv.trans eL.symm))
      (fun x => by
        change
          eL.symm (τ (eL (algebraMap K L x))) =
            algebraMap K L x
        rw [hcomm, τ.commutes, ← hcomm,
          eL.symm_apply_apply])
  refine
    { toFun := conjugate
      invFun := unconjugate
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro σ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, unconjugate]
  · intro τ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, unconjugate]
  · intro σ τ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, AlgEquiv.mul_apply]

@[simp]
theorem semilinearGaloisGroupCongr_apply_equiv
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (σ : Gal(L / K)) (x : L) :
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm σ (eL x) =
      eL (σ x) := by
  change eL (σ (eL.symm (eL x))) = eL (σ x)
  rw [eL.symm_apply_apply]

theorem SemilinearBaseCompatible.conjugation_apply
    {K K' L L' : Type}
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    {eK : K ≃+* K'} {eL : L ≃+* L'}
    (h : SemilinearBaseCompatible K K' L L' eK eL)
    (sigma : Gal(L / K)) (x : L) :
    semilinearGaloisGroupCongr
        K K' L L' eK eL h.commutes sigma (eL x) =
      eL (sigma x) :=
  semilinearGaloisGroupCongr_apply_equiv
    K K' L L' eK eL h.commutes sigma x

theorem abelianLocalArtinMonoidHom_semilinear_conjugation
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK) :
    (semilinearGaloisGroupCongr K K' L L' eK eL hcomm).toMonoidHom.comp
        (abelianLocalArtinMonoidHom K L) =
      (abelianLocalArtinMonoidHom K' L').comp
        (Units.map eK.toMonoidHom) := by
  let : Algebra K K' := eK.toRingHom.toAlgebra
  change
    (ValuativeRel.valuation K).HasExtension
      (ValuativeRel.valuation K') at hExt
  let : Algebra K L' :=
    ((algebraMap K' L').comp eK.toRingHom).toAlgebra
  let : Algebra L L' := eL.toRingHom.toAlgebra
  let : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (hcomm x).symm)
  let eKAlg : K ≃ₐ[K] K' :=
    { eK with
      commutes' := fun _ => rfl }
  let : FiniteDimensional K K' :=
    FiniteDimensional.of_surjective
      eKAlg.toLinearMap eKAlg.surjective
  let : Algebra.IsSeparable K K' :=
    AlgEquiv.Algebra.isSeparable eKAlg
  let :
      (ValuativeRel.valuation K).HasExtension
        (ValuativeRel.valuation K') :=
    hExt
  let conjugation :=
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
  let restriction :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  have hrestriction (τ : Gal(L' / K')) :
      restriction τ = conjugation.symm τ := by
    apply AlgEquiv.ext
    intro x
    apply eL.injective
    calc
      eL (restriction τ x) =
          τ (eL x) := by
        exact
          AlgEquiv.restrictNormal_commutes
            ((AlgEquiv.restrictScalarsHom K) τ) L x
      _ = eL (conjugation.symm τ x) := by
        simp [conjugation, semilinearGaloisGroupCongr]
  have hnorm (a : Kˣ) :
      normUnits K K' (Units.map eK.toMonoidHom a) = a := by
    apply Units.ext
    change Algebra.norm K (eK (a : K)) = (a : K)
    have hnorm :=
      normUnits_mapEquiv
        K K K K'
        (RingEquiv.refl K) eK
        (by
          apply RingHom.ext
          intro x
          rfl)
        a
    simpa [normUnits_apply_coe, Units.coe_mapEquiv, Algebra.norm_self] using
      congrArg Units.val hnorm
  have hnaturality :=
    abelianLocalArtinMonoidHom_norm_restriction K K' L L'
  apply MonoidHom.ext
  intro a
  have hpoint :=
    DFunLike.congr_fun hnaturality
      (Units.map eK.toMonoidHom a)
  change
    restriction
        (abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom a)) =
      abelianLocalArtinMonoidHom K L
        (normUnits K K' (Units.map eK.toMonoidHom a)) at hpoint
  rw [hrestriction, hnorm] at hpoint
  change
    conjugation (abelianLocalArtinMonoidHom K L a) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom a)
  calc
    conjugation (abelianLocalArtinMonoidHom K L a) =
        conjugation
          (conjugation.symm
            (abelianLocalArtinMonoidHom K' L'
              (Units.map eK.toMonoidHom a))) :=
      congrArg conjugation hpoint.symm
    _ =
        abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom a) :=
      conjugation.apply_symm_apply _

theorem abelianLocalArtinMonoidHom_semilinear_conjugation_apply
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) = algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ) :
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
        (abelianLocalArtinMonoidHom K L u) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom u) :=
  DFunLike.congr_fun
    (abelianLocalArtinMonoidHom_semilinear_conjugation
      K K' L L' eK eL hcomm hExt) u

theorem abelianLocalArtinMonoidHom_eq_one_of_semilinear
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) = algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ)
    (htrivial :
      abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) = 1) :
    abelianLocalArtinMonoidHom K L u = 1 := by
  let conjugation :=
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
  apply conjugation.injective
  calc
    conjugation (abelianLocalArtinMonoidHom K L u) =
        abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) :=
      abelianLocalArtinMonoidHom_semilinear_conjugation_apply
        K K' L L' eK eL hcomm hExt u
    _ = 1 := htrivial
    _ = conjugation 1 := (map_one conjugation).symm

theorem abelianLocalArtinMonoidHom_semilinear_action
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ) (z : L) :
    eL (abelianLocalArtinMonoidHom K L u z) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom u) (eL z) := by
  have hArtin :=
    DFunLike.congr_fun
      (abelianLocalArtinMonoidHom_semilinear_conjugation
        K K' L L' eK eL hcomm hExt) u
  calc
    eL (abelianLocalArtinMonoidHom K L u z) =
        semilinearGaloisGroupCongr
          K K' L L' eK eL hcomm
          (abelianLocalArtinMonoidHom K L u) (eL z) :=
      (semilinearGaloisGroupCongr_apply_equiv
        K K' L L' eK eL hcomm
        (abelianLocalArtinMonoidHom K L u) z).symm
    _ = abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) (eL z) :=
      congrArg (fun sigma : Gal(L' / K') => sigma (eL z)) hArtin

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicLocalization
section
open scoped NumberField
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

noncomputable def rationalCyclotomicLevelPrimitiveRoot
    (m : ℕ+) : KummerTheory.rationalCyclotomicLevel m :=
  Classical.choose
    (IsCyclotomicExtension.exists_isPrimitiveRoot
      (S := {(m : ℕ)})
      (n := (m : ℕ))
      ℚ (KummerTheory.rationalCyclotomicLevel m)
      (by simp) m.ne_zero)

abbrev rationalCyclotomicAdicAbsoluteValue
    (v : HeightOneSpectrum (𝓞 ℚ)) :=
  HeightOneSpectrum.adicAbv ℚ v

noncomputable def rationalCyclotomicChosenFinitePlaceExtension
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    AbsoluteValueExtension
      (rationalCyclotomicAdicAbsoluteValue v)
      (KummerTheory.rationalCyclotomicLevel m) :=
  chosenFinitePlaceExtension
    (L := KummerTheory.rationalCyclotomicLevel m) v

noncomputable instance rationalCyclotomicCompletionAlgebra
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicChosenFinitePlaceExtension m v).1.Completion :=
  AbsoluteValue.completionAlgebra
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2

abbrev rationalCyclotomicLocalizedCompletion
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :=
  LocalizedCompletion
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)

noncomputable local instance localizedRationalCyclotomicBaseAlgebra
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) :=
  localizedCompletionBaseAlgebra
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)

noncomputable instance rationalCyclotomicLocalizedCompletionFinite
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    FiniteDimensional (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) :=
  localizedCompletionModuleFinite
    (rationalCyclotomicAdicAbsoluteValue v)
    (RayClass.adicAbv_isNontrivial v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)

noncomputable instance rationalCyclotomicLocalizedCompletionIsAlgebraic
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra.IsAlgebraic (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) :=
  AbsoluteValue.algebraicLocalization_isAlgebraic
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2

theorem rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot
    (m : ℕ+) :
    IsPrimitiveRoot (rationalCyclotomicLevelPrimitiveRoot m)
      (m : ℕ) :=
  Classical.choose_spec
    (IsCyclotomicExtension.exists_isPrimitiveRoot
      (S := {(m : ℕ)})
      (n := (m : ℕ))
      ℚ (KummerTheory.rationalCyclotomicLevel m)
      (by simp) m.ne_zero)

section RationalGlobalToLocalized

private theorem rationalCyclotomicLocalizedCompletion_charZero
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    CharZero (rationalCyclotomicLocalizedCompletion m v) :=
  charZero_of_injective_ringHom
    ((AbsoluteValue.toAlgebraicLocalization
      (rationalCyclotomicAdicAbsoluteValue v)
      (rationalCyclotomicChosenFinitePlaceExtension m v).1
      (rationalCyclotomicChosenFinitePlaceExtension m v).2).comp
      (algebraMap ℚ (KummerTheory.rationalCyclotomicLevel m))).injective

noncomputable local instance instanceRationalCyclotomicLocalization1RationalCyclotomicLocalizedCompletion_charZero :
    CatalanProofSupport.instanceType (@rationalCyclotomicLocalizedCompletion_charZero) := @rationalCyclotomicLocalizedCompletion_charZero


set_option maxHeartbeats 1000000 in
noncomputable def rationalCyclotomicGlobalToLocalizedAlgHom
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    KummerTheory.rationalCyclotomicLevel m →ₐ[ℚ]
      rationalCyclotomicLocalizedCompletion m v :=
  (AbsoluteValue.toAlgebraicLocalization
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2).toRatAlgHom

@[simp]
theorem rationalCyclotomicGlobalToLocalizedAlgHom_apply
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ))
    (x : KummerTheory.rationalCyclotomicLevel m) :
    rationalCyclotomicGlobalToLocalizedAlgHom m v x =
      AbsoluteValue.toAlgebraicLocalization
        (rationalCyclotomicAdicAbsoluteValue v)
        (rationalCyclotomicChosenFinitePlaceExtension m v).1
        (rationalCyclotomicChosenFinitePlaceExtension m v).2 x :=
  rfl

noncomputable def rationalCyclotomicLocalizedPrimitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicLocalizedCompletion m v :=
  AbsoluteValue.toAlgebraicLocalization
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2
    (rationalCyclotomicLevelPrimitiveRoot m)

@[simp]
theorem rationalCyclotomicGlobalToLocalizedAlgHom_primitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicGlobalToLocalizedAlgHom m v
        (rationalCyclotomicLevelPrimitiveRoot m) =
      rationalCyclotomicLocalizedPrimitiveRoot m v :=
  rfl

theorem rationalCyclotomicLocalizedPrimitiveRoot_isPrimitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsPrimitiveRoot
      (rationalCyclotomicLocalizedPrimitiveRoot m v) (m : ℕ) := by
  exact
    (rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot m).map_of_injective
      (rationalCyclotomicGlobalToLocalizedAlgHom m v).injective

end RationalGlobalToLocalized

theorem rationalCyclotomicLevelPrimitiveRoot_adjoin_eq_top
    (m : ℕ+) :
    IntermediateField.adjoin ℚ
        ({rationalCyclotomicLevelPrimitiveRoot m} :
          Set (KummerTheory.rationalCyclotomicLevel m)) =
      ⊤ := by
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  exact
    IntermediateField.adjoin_eq_top_of_algebra
      ℚ
      ({rationalCyclotomicLevelPrimitiveRoot m} :
        Set (KummerTheory.rationalCyclotomicLevel m))
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top
        (rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot m))

theorem
    rationalCyclotomicLocalizedPrimitiveRoot_adjoin_eq_top
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IntermediateField.adjoin
        (rationalCyclotomicAdicAbsoluteValue v).Completion
        {rationalCyclotomicLocalizedPrimitiveRoot m v} =
      ⊤ := by
  exact localizedCompletion_adjoin_image_eq_top_of_adjoin_eq_top
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)
    (rationalCyclotomicLevelPrimitiveRoot m)
    (rationalCyclotomicLevelPrimitiveRoot_adjoin_eq_top m)

theorem rationalCyclotomicLocalizedPrimitiveRoot_algebraAdjoin_eq_top
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
      ({rationalCyclotomicLocalizedPrimitiveRoot m v} :
        Set (rationalCyclotomicLocalizedCompletion m v)) = ⊤ := by
  exact
    IntermediateField.adjoin_eq_top_iff.mp
      (show
        IntermediateField.adjoin
            (rationalCyclotomicAdicAbsoluteValue v).Completion
            {rationalCyclotomicLocalizedPrimitiveRoot m v} =
          ⊤
        from
          rationalCyclotomicLocalizedPrimitiveRoot_adjoin_eq_top
            m v)

theorem rationalCyclotomicLevel_localizedCompletion_isCyclotomicExtension
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsCyclotomicExtension {(m : ℕ)}
      (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) := by
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  let ζv : rationalCyclotomicLocalizedCompletion m v :=
    rationalCyclotomicLocalizedPrimitiveRoot m v
  have hζv : IsPrimitiveRoot ζv (m : ℕ) :=
    rationalCyclotomicLocalizedPrimitiveRoot_isPrimitiveRoot m v
  have hAdjoin :
      Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
        ({ζv} : Set (rationalCyclotomicLocalizedCompletion m v)) = ⊤ := by
    simpa [ζv] using
      rationalCyclotomicLocalizedPrimitiveRoot_algebraAdjoin_eq_top m v
  exact
    IsCyclotomicExtension.equiv {(m : ℕ)}
      (rationalCyclotomicAdicAbsoluteValue v).Completion
      (Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
        ({ζv} : Set (rationalCyclotomicLocalizedCompletion m v)))
      (h := hζv.adjoin_isCyclotomicExtension
        (rationalCyclotomicAdicAbsoluteValue v).Completion)
      ((Subalgebra.equivOfEq _ _ hAdjoin).trans Subalgebra.topEquiv)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.LocalConductor
section
open scoped NumberField

noncomputable section

namespace RayClass

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

def localHigherUnitClassSubgroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Subgroup (IdeleClassGroup K) :=
  (localHigherUnitGroup v n).map
    (IdeleGroup.finitePlaceIdeleClass v)

theorem localHigherUnitClassSubgroup_le_congruenceSubgroup
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K)) :
    localHigherUnitClassSubgroup v (m.finitePart v) ≤
      m.congruenceSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  change
    IdeleGroup.finitePlaceIdeleClass v x ∈
      m.congruenceSubgroup
  rw [Modulus.congruenceSubgroup]
  refine ⟨IdeleGroup.finitePlaceIdele v x, ?_, rfl⟩
  apply Subgroup.mem_sup_left
  rw [Modulus.mem_ideleCongruenceSubgroup_iff]
  refine
    ⟨m.infiniteCongruenceSubgroup.one_mem, ?_⟩
  rw [mem_finiteCongruenceSubgroup_iff]
  intro w
  change
    IdeleGroup.finiteComponent w
        (IdeleGroup.finitePlaceIdele v x) ∈
      localHigherUnitGroup w (m.finitePart w)
  by_cases hw : w = v
  · subst w
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
    change
      x ∈
        (localHigherUnitGroup v (m.finitePart v) :
          Set (v.adicCompletion K)ˣ)
    exact hx
  · rw [
      IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
        v w x hw]
    exact (localHigherUnitGroup w (m.finitePart w)).one_mem

end RayClass
end
end


-- Catalan.Thaine.AuxiliaryIntegerData
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma exists_circular_hilbert90_data
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) :
    ∃ (eta : (𝓞 (A3.Bsub p ell))ˣ)
      (tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell) (alpha : 𝓞 (A3.Bsub p ell)),
      alpha ≠ 0 ∧
      tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val ∧
      orderOf tau = ell - 1 ∧
      (∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
        sigma ∈ Subgroup.zpowers tau) ∧
      A3.integralAut tau alpha = (eta : 𝓞 (A3.Bsub p ell)) * alpha ∧
      Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 ∧
      ∀ P : Ideal (𝓞 (A3.Bsub p ell)), P.IsMaximal → (ell : 𝓞 (A3.Bsub p ell)) ∈ P →
        (eta : 𝓞 (A3.Bsub p ell)) -
          algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) ∈ P := by
  obtain ⟨eta, hnorm, hres⟩ := auxiliary_norm_unit p ell hp2 hpe hell d hd
  obtain ⟨tau, htau, horder, hgen, alpha, halpha, heq⟩ :=
    auxiliary_integral_hilbert90 p ell hpe s hs eta hnorm
  exact ⟨eta, tau, alpha, halpha, htau, horder, hgen, heq, hnorm, hres⟩

end Catalan.Thaine
end
end

