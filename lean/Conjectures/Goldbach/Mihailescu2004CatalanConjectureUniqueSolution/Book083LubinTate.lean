import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book078LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book081LocalClassFieldTheory

-- ClassFieldTheory.AlgebraicNumberTheory.SUnit.Herbrand
section
open scoped BigOperators Classical NumberField nonZeroDivisors Pointwise
open IsDedekindDomain Module

noncomputable section

open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

section LogarithmicQuotient

noncomputable abbrev fullLogLatticeDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.fullLogLattice (K := L) S) := by
  letI := sUnitMulDistribMulAction K L S hS
  letI := additiveSUnitDistribMulAction K L S hS
  letI := logPlaceMulAction K L S hS
  letI := fullLogSpaceDistribMulAction K L S hS
  letI := logHyperplaneDistribMulAction K L S hS
  exact
    { smul := fun σ z =>
        ⟨σ • (z :
            SUnitGroup.LogHyperplane (K := L) S),
          fullLogLattice_smul_mem K L hS
            σ z.1 z.2⟩
      one_smul := by
        intro z
        apply Subtype.ext
        exact one_smul (L ≃ₐ[K] L)
          (z : SUnitGroup.LogHyperplane (K := L) S)
      mul_smul := by
        intro σ τ z
        apply Subtype.ext
        exact mul_smul σ τ
          (z : SUnitGroup.LogHyperplane (K := L) S)
      smul_zero := by
        intro σ
        apply Subtype.ext
        exact DistribMulAction.smul_zero σ
      smul_add := by
        intro σ z z'
        apply Subtype.ext
        exact DistribMulAction.smul_add σ
          (z : SUnitGroup.LogHyperplane (K := L) S)
          (z' : SUnitGroup.LogHyperplane (K := L) S) }

noncomputable def sUnitFullLogMulHom
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup (K := L) S →*
      Multiplicative
        (SUnitGroup.fullLogLattice (K := L) S) where
  toFun x :=
    Multiplicative.ofAdd
      ⟨SUnitGroup.fullLog (K := L) S
          (Additive.ofMul x), by
        rw [SUnitGroup.fullLogLattice_eq_range]
        exact ⟨Additive.ofMul x, rfl⟩⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact map_zero
      (SUnitGroup.fullLog (K := L) S)
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact map_add
      (SUnitGroup.fullLog (K := L) S)
      (Additive.ofMul x) (Additive.ofMul y)

theorem sUnitFullLogMulHom_surjective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Surjective
      (sUnitFullLogMulHom L S) := by
  intro z
  have hz :
      (Multiplicative.toAdd z :
          SUnitGroup.fullLogLattice (K := L) S).1 ∈
        LinearMap.range
          (SUnitGroup.fullLog (K := L) S).toIntLinearMap := by
    rw [← SUnitGroup.fullLogLattice_eq_range]
    exact
      (Multiplicative.toAdd z :
        SUnitGroup.fullLogLattice (K := L) S).2
  obtain ⟨x, hx⟩ := hz
  refine ⟨Additive.toMul x, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change
    SUnitGroup.fullLog (K := L) S x =
      (Multiplicative.toAdd z :
        SUnitGroup.fullLogLattice (K := L) S).1
  exact hx

theorem sUnitFullLogMulHom_ker
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (sUnitFullLogMulHom L S).ker =
      CommGroup.torsion
        (SUnitGroup (K := L) S) := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hxlog :
        SUnitGroup.fullLog (K := L) S
            (Additive.ofMul x) = 0 := by
      have hx' :=
        congrArg
          (fun z :
              Multiplicative
                (SUnitGroup.fullLogLattice
                  (K := L) S) =>
            ((Multiplicative.toAdd z :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S))
          hx
      exact hx'
    have hxt :=
      (SUnitGroup.fullLog_eq_zero_iff
        (K := L) S (Additive.ofMul x)).mp hxlog
    change IsOfFinOrder x
    exact isOfFinAddOrder_ofMul_iff.mp hxt
  · intro hxt
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply
      (SUnitGroup.fullLog_eq_zero_iff
        (K := L) S (Additive.ofMul x)).mpr
    change IsOfFinAddOrder (Additive.ofMul x)
    exact isOfFinAddOrder_ofMul_iff.mpr hxt

omit [NumberField K] in

theorem sUnitFullLogMulHom_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    letI _sUnitAction :=
      sUnitMulDistribMulAction K L S hS
    letI _latticeAction :=
      fullLogLatticeDistribMulAction K L S hS
    letI _multiplicativeLatticeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) :=
      multiplicativeDistribMulAction
    ∀ (σ : L ≃ₐ[K] L)
      (x : SUnitGroup (K := L) S),
      sUnitFullLogMulHom L S (σ • x) =
        σ • sUnitFullLogMulHom L S x := by
  let sUnitAction :=
    sUnitMulDistribMulAction K L S hS
  let additiveSUnitAction :=
    additiveSUnitDistribMulAction K L S hS
  let logPlaceAction :=
    logPlaceMulAction K L S hS
  let fullLogSpaceAction :=
    fullLogSpaceDistribMulAction K L S hS
  let logHyperplaneAction :=
    logHyperplaneDistribMulAction K L S hS
  let latticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let multiplicativeLatticeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S)) :=
    multiplicativeDistribMulAction
  intro σ x
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact fullLog_smul K L hS σ (Additive.ofMul x)

noncomputable def rootsOfUnityEquivSUnitTorsion
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    NumberField.Units.torsion L ≃*
      CommGroup.torsion
        (SUnitGroup (K := L) S) :=
  ((NumberField.Units.torsion L).equivMapOfInjective
      (SUnitGroup.fromNumberFieldUnits (K := L) S)
      (SUnitGroup.fromNumberFieldUnits_injective
        (K := L) S)).trans
    (MulEquiv.subgroupCongr
      (SUnitGroup.torsion_eq_rootsOfUnity_range
        (K := L) S).symm)

theorem sUnitTorsionFinite
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Finite
      (CommGroup.torsion
        (SUnitGroup (K := L) S)) :=
  Finite.of_equiv
    (NumberField.Units.torsion L)
    (rootsOfUnityEquivSUnitTorsion L S).toEquiv

omit [NumberField K] in

theorem sUnitTorsion_stable
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    letI _sUnitAction :=
      sUnitMulDistribMulAction K L S hS
    ∀ (σ : L ≃ₐ[K] L)
      (x : SUnitGroup (K := L) S),
      x ∈ CommGroup.torsion
          (SUnitGroup (K := L) S) →
        σ • x ∈ CommGroup.torsion
          (SUnitGroup (K := L) S) := by
  let sUnitAction :=
    sUnitMulDistribMulAction K L S hS
  intro σ x hx
  exact
    CommGroup.le_comap_torsion
      (MulDistribMulAction.toMonoidHom
        (SUnitGroup (K := L) S) σ) hx

theorem sUnitTorsion_fullLog_exact
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∀ x : SUnitGroup (K := L) S,
      sUnitFullLogMulHom L S x = 1 ↔
        ∃ t :
            CommGroup.torsion
              (SUnitGroup (K := L) S),
          (CommGroup.torsion
            (SUnitGroup (K := L) S)).subtype t = x := by
  intro x
  constructor
  · intro hx
    have hxt :
        x ∈ CommGroup.torsion
          (SUnitGroup (K := L) S) := by
      rw [← sUnitFullLogMulHom_ker L S]
      exact hx
    exact ⟨⟨x, hxt⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    have ht :
        ((t :
            CommGroup.torsion
              (SUnitGroup (K := L) S)) :
          SUnitGroup (K := L) S) ∈
            (sUnitFullLogMulHom L S).ker := by
      rw [sUnitFullLogMulHom_ker L S]
      exact t.2
    exact ht

end LogarithmicQuotient

section DiagonalExtension

theorem mem_fullLogHyperplaneDiagonalLattice_iff
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (z :
      SUnitGroup.LogHyperplane (K := L) S × ℝ) :
    z ∈ fullLogHyperplaneDiagonalLattice L S ↔
      z.1 ∈ SUnitGroup.fullLogLattice (K := L) S ∧
        ∃ n : ℤ, (n : ℝ) = z.2 := by
  let b :=
    fullLogHyperplaneDiagonalBasis L S
  constructor
  · intro hz
    have hzrepr :
        ∀ i, b.repr z i ∈
          Set.range (algebraMap ℤ ℝ) :=
      (b.mem_span_iff_repr_mem ℤ _).mp hz
    have hzfirst :
        z.1 ∈
          SUnitGroup.fullLogLattice (K := L) S := by
      rw [←
        (Module.Free.chooseBasis ℤ
          (SUnitGroup.fullLogLattice
            (K := L) S)).ofZLatticeBasis_span ℝ]
      apply
        ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
          ℤ _).mpr
      intro j
      simpa only [b, fullLogHyperplaneDiagonalBasis,
        Basis.prod_repr_inl] using hzrepr (Sum.inl j)
    have hzsecond :=
      hzrepr (Sum.inr ())
    simp only [b, fullLogHyperplaneDiagonalBasis,
      Basis.prod_repr_inr, Basis.singleton_repr] at hzsecond
    exact ⟨hzfirst, hzsecond⟩
  · rintro ⟨hzfirst, ⟨n, hn⟩⟩
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    cases i with
    | inl j =>
        have hzspan :
            z.1 ∈
              Submodule.span ℤ
                (Set.range (fullLogLatticeRealBasis L S)) := by
          simpa only [fullLogLatticeRealBasis,
            (Module.Free.chooseBasis ℤ
              (SUnitGroup.fullLogLattice
                (K := L) S)).ofZLatticeBasis_span ℝ] using
            hzfirst
        have hzcoord :=
          ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
            ℤ _).mp hzspan j
        simpa only [b, fullLogHyperplaneDiagonalBasis,
          Basis.prod_repr_inl] using hzcoord
    | inr j =>
        refine ⟨n, ?_⟩
        simpa [b, fullLogHyperplaneDiagonalBasis,
          Basis.prod_repr_inr, Basis.singleton_repr,
          RingHom.id_apply] using hn

noncomputable def fullLogLatticeProdIntToExtended
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (SUnitGroup.fullLogLattice (K := L) S × ℤ) →ₗ[ℤ]
      extendedFullLogLattice L S := by
  let e :=
    fullLogSpaceEquivHyperplaneProd L S
  refine
    { toFun := fun z =>
        ⟨e.symm
            (((z.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ)), ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · change
      fullLogSpaceSplit L S
          (e.symm
            (((z.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) ∈
        fullLogHyperplaneDiagonalLattice L S
    rw [show
      fullLogSpaceSplit L S
          (e.symm
            (((z.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) =
        (((z.1 :
            SUnitGroup.fullLogLattice
              (K := L) S) :
          SUnitGroup.LogHyperplane (K := L) S),
          (z.2 : ℝ)) by
      exact e.apply_symm_apply _]
    exact
      (mem_fullLogHyperplaneDiagonalLattice_iff
        L S _).mpr ⟨z.1.2, ⟨z.2, rfl⟩⟩
  · intro x y
    apply Subtype.ext
    change
      e.symm
          (((((x + y).1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S)),
            (((x + y).2 : ℤ) : ℝ)) =
        e.symm
            ((((x.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (x.2 : ℝ))) +
          e.symm
            ((((y.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (y.2 : ℝ)))
    rw [← e.symm.map_add]
    congr 1
    ext <;> simp
  · intro n x
    apply Subtype.ext
    change
      e.symm
          (((((n • x).1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S)),
            ((((n • x).2 : ℤ) : ℝ))) =
        n •
          e.symm
            ((((x.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (x.2 : ℝ)))
    rw [← map_zsmul]
    congr 1
    ext <;> simp

theorem fullLogLatticeProdIntToExtended_bijective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Bijective
      (fullLogLatticeProdIntToExtended L S) := by
  let e :=
    fullLogSpaceEquivHyperplaneProd L S
  constructor
  · intro x y hxy
    have hxy' :=
      congrArg
        (fun z : extendedFullLogLattice L S =>
          e (z :
            SUnitGroup.FullLogSpace (K := L) S))
        hxy
    have hpairs :
        (((x.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
            (x.2 : ℝ)) =
          (((y.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
            (y.2 : ℝ)) := by
      change
        e (e.symm
            (((x.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (x.2 : ℝ))) =
          e (e.symm
            (((y.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (y.2 : ℝ))) at hxy'
      simpa only [e, LinearEquiv.apply_symm_apply] using hxy'
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hpairs
    · have hs :
          (x.2 : ℝ) = (y.2 : ℝ) :=
        congrArg Prod.snd hpairs
      exact Int.cast_injective hs
  · intro y
    have hy :
        fullLogSpaceSplit L S
            (y :
              SUnitGroup.FullLogSpace (K := L) S) ∈
          fullLogHyperplaneDiagonalLattice L S :=
      y.2
    obtain ⟨hyfirst, n, hn⟩ :=
      (mem_fullLogHyperplaneDiagonalLattice_iff
        L S _).mp hy
    let x :
        SUnitGroup.fullLogLattice (K := L) S × ℤ :=
      (⟨(fullLogSpaceSplit L S
          (y :
            SUnitGroup.FullLogSpace (K := L) S)).1,
        hyfirst⟩, n)
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply e.injective
    change
      e (e.symm
          (((x.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
            (x.2 : ℝ))) =
        e (y :
          SUnitGroup.FullLogSpace (K := L) S)
    rw [e.apply_symm_apply]
    change
      ((fullLogSpaceSplit L S
          (y :
            SUnitGroup.FullLogSpace (K := L) S)).1,
        (n : ℝ)) =
      fullLogSpaceSplit L S
        (y :
          SUnitGroup.FullLogSpace (K := L) S)
    exact Prod.ext rfl hn

noncomputable def extendedFullLogLatticeEquivProdInt
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    extendedFullLogLattice L S ≃ₗ[ℤ]
      (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
  (LinearEquiv.ofBijective
    (fullLogLatticeProdIntToExtended L S)
    (fullLogLatticeProdIntToExtended_bijective L S)).symm

noncomputable abbrev fullLogLatticeProdIntDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.fullLogLattice (K := L) S × ℤ) := by
  letI :=
    fullLogLatticeDistribMulAction K L S hS
  exact
    { smul := fun σ z => (σ • z.1, z.2)
      one_smul := by
        intro z
        apply Prod.ext
        · exact one_smul (L ≃ₐ[K] L) z.1
        · rfl
      mul_smul := by
        intro σ τ z
        apply Prod.ext
        · exact mul_smul σ τ z.1
        · rfl
      smul_zero := by
        intro σ
        apply Prod.ext
        · exact DistribMulAction.smul_zero σ
        · rfl
      smul_add := by
        intro σ z z'
        apply Prod.ext
        · exact DistribMulAction.smul_add σ z.1 z'.1
        · rfl }

omit [NumberField K] in

theorem fullLogLatticeProdIntToExtended_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _extendedAction :
        DistribMulAction (L ≃ₐ[K] L)
          (extendedFullLogLattice L S) :=
      completePermutationLatticeDistribMulAction
        ρ (extendedFullLogLattice L S)
        (extendedFullLogLattice_permutation_stable
          K L hS)
    letI _productAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
      fullLogLatticeProdIntDistribMulAction K L S hS
    ∀ (σ : L ≃ₐ[K] L)
      (z :
        SUnitGroup.fullLogLattice (K := L) S × ℤ),
      fullLogLatticeProdIntToExtended L S
          (_productAction.toMulAction.toSemigroupAction.toSMul.smul
            σ z) =
        _extendedAction.toMulAction.toSemigroupAction.toSMul.smul
          σ (fullLogLatticeProdIntToExtended L S z) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let sUnitAction :=
    sUnitMulDistribMulAction K L S hS
  let additiveSUnitAction :=
    additiveSUnitDistribMulAction K L S hS
  let logPlaceAction :=
    logPlaceMulAction K L S hS
  let fullLogSpaceAction :=
    fullLogSpaceDistribMulAction K L S hS
  let logHyperplaneAction :=
    logHyperplaneDistribMulAction K L S hS
  let fullLogLatticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let extendedAction :
      DistribMulAction (L ≃ₐ[K] L)
        (extendedFullLogLattice L S) :=
    completePermutationLatticeDistribMulAction
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS)
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  intro σ z
  apply Subtype.ext
  apply fullLogSpaceSplit_injective L S
  apply Prod.ext
  · change
      (fullLogSpaceSplit L S
        ((fullLogSpaceEquivHyperplaneProd L S).symm
          (((σ • z.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ)))).1 =
        (fullLogSpaceSplit L S
          (permutationRepresentation ρ σ
            ((fullLogSpaceEquivHyperplaneProd L S).symm
              (((z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
                (z.2 : ℝ))))).1
    rw [permutationRepresentation_logPlace K L hS,
      fullLogSpaceSplit_fst_smul K L hS]
    rw [show
      fullLogSpaceSplit L S
          ((fullLogSpaceEquivHyperplaneProd L S).symm
            (((σ • z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) =
        (((σ • z.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
          (z.2 : ℝ)) by
      exact
        (fullLogSpaceEquivHyperplaneProd L S).apply_symm_apply _]
    rw [show
      fullLogSpaceSplit L S
          ((fullLogSpaceEquivHyperplaneProd L S).symm
            (((z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) =
        (((z.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
          (z.2 : ℝ)) by
      exact
        (fullLogSpaceEquivHyperplaneProd L S).apply_symm_apply _]
    change
      σ • (z.1 :
          SUnitGroup.LogHyperplane (K := L) S) =
        σ • (z.1 :
          SUnitGroup.LogHyperplane (K := L) S)
    rfl
  · change
      (fullLogSpaceSplit L S
        ((fullLogSpaceEquivHyperplaneProd L S).symm
          (((σ • z.1 :
                SUnitGroup.fullLogLattice
                  (K := L) S) :
              SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ)))).2 =
        (fullLogSpaceSplit L S
          (permutationRepresentation ρ σ
            ((fullLogSpaceEquivHyperplaneProd L S).symm
              (((z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
                (z.2 : ℝ))))).2
    rw [permutationRepresentation_logPlace K L hS,
      fullLogSpaceSplit_snd_smul K L hS]
    rw [show
      fullLogSpaceSplit L S
          ((fullLogSpaceEquivHyperplaneProd L S).symm
            (((σ • z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) =
        (((σ • z.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
          (z.2 : ℝ)) by
      exact
        (fullLogSpaceEquivHyperplaneProd L S).apply_symm_apply _]
    rw [show
      fullLogSpaceSplit L S
          ((fullLogSpaceEquivHyperplaneProd L S).symm
            (((z.1 :
                  SUnitGroup.fullLogLattice
                    (K := L) S) :
                SUnitGroup.LogHyperplane (K := L) S),
              (z.2 : ℝ))) =
        (((z.1 :
              SUnitGroup.fullLogLattice
                (K := L) S) :
            SUnitGroup.LogHyperplane (K := L) S),
          (z.2 : ℝ)) by
      exact
        (fullLogSpaceEquivHyperplaneProd L S).apply_symm_apply _]

omit [NumberField K] in

theorem extendedFullLogLatticeEquivProdInt_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _extendedAction :
        DistribMulAction (L ≃ₐ[K] L)
          (extendedFullLogLattice L S) :=
      completePermutationLatticeDistribMulAction
        ρ (extendedFullLogLattice L S)
        (extendedFullLogLattice_permutation_stable
          K L hS)
    letI _productAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
      fullLogLatticeProdIntDistribMulAction K L S hS
    ∀ (σ : L ≃ₐ[K] L)
      (x : extendedFullLogLattice L S),
      extendedFullLogLatticeEquivProdInt L S
          (_extendedAction.toMulAction.toSemigroupAction.toSMul.smul
            σ x) =
        _productAction.toMulAction.toSemigroupAction.toSMul.smul
          σ (extendedFullLogLatticeEquivProdInt L S x) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let sUnitAction :=
    sUnitMulDistribMulAction K L S hS
  let additiveSUnitAction :=
    additiveSUnitDistribMulAction K L S hS
  let logPlaceAction :=
    logPlaceMulAction K L S hS
  let fullLogSpaceAction :=
    fullLogSpaceDistribMulAction K L S hS
  let logHyperplaneAction :=
    logHyperplaneDistribMulAction K L S hS
  let fullLogLatticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let extendedAction :
      DistribMulAction (L ≃ₐ[K] L)
        (extendedFullLogLattice L S) :=
    completePermutationLatticeDistribMulAction
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS)
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  intro σ x
  let e :=
    extendedFullLogLatticeEquivProdInt L S
  apply e.symm.injective
  have hmap :=
    fullLogLatticeProdIntToExtended_equivariant
      K L hS σ (e x)
  change
    e.symm
        (productAction.toMulAction.toSemigroupAction.toSMul.smul
          σ (e x)) =
      extendedAction.toMulAction.toSemigroupAction.toSMul.smul
        σ (e.symm (e x)) at hmap
  rw [e.symm_apply_apply, hmap,
    e.symm_apply_apply]

end DiagonalExtension

section LogLatticeHerbrand

def fullLogLatticeProdIntIncl
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Multiplicative
        (SUnitGroup.fullLogLattice (K := L) S) →*
      Multiplicative
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) where
  toFun z :=
    Multiplicative.ofAdd
      (Multiplicative.toAdd z, 0)
  map_one' := rfl
  map_mul' _ _ := rfl

def fullLogLatticeProdIntProj
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Multiplicative
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) →*
      Multiplicative ℤ where
  toFun z :=
    Multiplicative.ofAdd
      (Multiplicative.toAdd z).2
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def extendedFullLogLatticeMulEquivProdInt
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Multiplicative (extendedFullLogLattice L S) ≃*
      Multiplicative
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
  (extendedFullLogLatticeEquivProdInt L S).toAddEquiv.toMultiplicative

omit [NumberField K] in

theorem extendedFullLogLatticeMulEquivProdInt_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _extendedAction :
        DistribMulAction (L ≃ₐ[K] L)
          (extendedFullLogLattice L S) :=
      completePermutationLatticeDistribMulAction
        ρ (extendedFullLogLattice L S)
        (extendedFullLogLattice_permutation_stable
          K L hS)
    letI _extendedMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S)) :=
      multiplicativeDistribMulAction
    letI _productAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
      fullLogLatticeProdIntDistribMulAction K L S hS
    letI _productMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
      multiplicativeDistribMulAction
    ∀ (σ : L ≃ₐ[K] L)
      (x : Multiplicative (extendedFullLogLattice L S)),
      extendedFullLogLatticeMulEquivProdInt L S
          (_extendedMultiplicativeAction.toMulAction.toSemigroupAction.toSMul.smul
            σ x) =
        _productMultiplicativeAction.toMulAction.toSemigroupAction.toSMul.smul
          σ (extendedFullLogLatticeMulEquivProdInt L S x) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let sUnitAction :=
    sUnitMulDistribMulAction K L S hS
  let additiveSUnitAction :=
    additiveSUnitDistribMulAction K L S hS
  let logPlaceAction :=
    logPlaceMulAction K L S hS
  let fullLogSpaceAction :=
    fullLogSpaceDistribMulAction K L S hS
  let logHyperplaneAction :=
    logHyperplaneDistribMulAction K L S hS
  let fullLogLatticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let extendedAction :
      DistribMulAction (L ≃ₐ[K] L)
        (extendedFullLogLattice L S) :=
    completePermutationLatticeDistribMulAction
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS)
  let extendedMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (extendedFullLogLattice L S)) :=
    multiplicativeDistribMulAction
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  let productMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
    multiplicativeDistribMulAction
  intro σ x
  apply Multiplicative.toAdd.injective
  change
    extendedFullLogLatticeEquivProdInt L S
        (extendedAction.toMulAction.toSemigroupAction.toSMul.smul
          σ (Multiplicative.toAdd x)) =
      productAction.toMulAction.toSemigroupAction.toSMul.smul
        σ
        (extendedFullLogLatticeEquivProdInt L S
          (Multiplicative.toAdd x))
  exact
    extendedFullLogLatticeEquivProdInt_equivariant
      K L hS σ (Multiplicative.toAdd x)

omit [NumberField K] in

theorem fullLogLatticeProdIntIncl_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    letI _latticeAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S) :=
      fullLogLatticeDistribMulAction K L S hS
    letI _latticeMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) :=
      multiplicativeDistribMulAction
    letI _productAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
      fullLogLatticeProdIntDistribMulAction K L S hS
    letI _productMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
      multiplicativeDistribMulAction
    ∀ (σ : L ≃ₐ[K] L)
      (z :
        Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S)),
      fullLogLatticeProdIntIncl L S (σ • z) =
        σ • fullLogLatticeProdIntIncl L S z := by
  let latticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let latticeMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S)) :=
    multiplicativeDistribMulAction
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  let productMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
    multiplicativeDistribMulAction
  intro σ z
  rfl

omit [NumberField K] in

theorem fullLogLatticeProdIntProj_equivariant
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    letI _latticeAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S) :=
      fullLogLatticeDistribMulAction K L S hS
    letI _productAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
      fullLogLatticeProdIntDistribMulAction K L S hS
    letI _productMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
      multiplicativeDistribMulAction
    letI _integerAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative ℤ) :=
      trivialIntMulDistribMulAction (L ≃ₐ[K] L)
    ∀ (σ : L ≃ₐ[K] L)
      (z :
        Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)),
      fullLogLatticeProdIntProj L S (σ • z) =
        σ • fullLogLatticeProdIntProj L S z := by
  let latticeAction :=
    fullLogLatticeDistribMulAction K L S hS
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  let productMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
    multiplicativeDistribMulAction
  let integerAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative ℤ) :=
    trivialIntMulDistribMulAction (L ≃ₐ[K] L)
  intro σ z
  rfl

theorem fullLogLatticeProdInt_exact
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∀ z :
        Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ),
      fullLogLatticeProdIntProj L S z = 1 ↔
        ∃ x :
            Multiplicative
              (SUnitGroup.fullLogLattice (K := L) S),
          fullLogLatticeProdIntIncl L S x = z := by
  intro z
  constructor
  · intro hz
    refine
      ⟨Multiplicative.ofAdd
          (Multiplicative.toAdd z).1, ?_⟩
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · rfl
    · exact (congrArg Multiplicative.toAdd hz).symm
  · rintro ⟨x, rfl⟩
    rfl

theorem fullLogLatticeProdIntIncl_injective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Injective
      (fullLogLatticeProdIntIncl L S) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  exact
    congrArg
      (fun z :
          Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ) =>
        (Multiplicative.toAdd z).1) hxy

theorem fullLogLatticeProdIntProj_surjective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Surjective
      (fullLogLatticeProdIntProj L S) := by
  intro z
  exact
    ⟨Multiplicative.ofAdd
        (0, Multiplicative.toAdd z), rfl⟩

theorem fullLogLattice_herbrandQuotient_eq_stabilizerProduct_div_card
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _latticeAction :
        DistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup.fullLogLattice (K := L) S) :=
      fullLogLatticeDistribMulAction K L S hS
    letI _latticeMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) :=
      multiplicativeDistribMulAction
    letI _orbitFintype :
        Fintype
          (MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S)) :=
      Fintype.ofFinite _
    letI _stabilizerFintype :
        ∀ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          Fintype (permutationOrbitStabilizer ω) :=
      fun _ => Fintype.ofFinite _
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S))
          _ _ _ _ σ h.1 h.2 =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let latticeAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S) :=
    fullLogLatticeDistribMulAction K L S hS
  let latticeMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S)) :=
    multiplicativeDistribMulAction
  let productAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S × ℤ) :=
    fullLogLatticeProdIntDistribMulAction K L S hS
  let productMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)) :=
    multiplicativeDistribMulAction
  let integerAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative ℤ) :=
    trivialIntMulDistribMulAction (L ≃ₐ[K] L)
  let extendedAction :
      DistribMulAction (L ≃ₐ[K] L)
        (extendedFullLogLattice L S) :=
    completePermutationLatticeDistribMulAction
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS)
  let extendedMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (extendedFullLogLattice L S)) :=
    multiplicativeDistribMulAction
  let orbitFintype :
      Fintype
        (MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S)) :=
    Fintype.ofFinite _
  let stabilizerFintype :
      ∀ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S),
        Fintype (permutationOrbitStabilizer ω) :=
    fun _ => Fintype.ofFinite _
  obtain ⟨hExtended, hExtendedValue⟩ :=
    extendedFullLogLattice_herbrandQuotient_eq_stabilizerProduct
      K L hS σ hgen
  let extendedH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S))) :=
    hExtended.1
  let extendedHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S)) σ) :=
    hExtended.2
  let e :=
    extendedFullLogLatticeMulEquivProdInt L S
  have he :
      ∀ (τ : L ≃ₐ[K] L)
        (x : Multiplicative (extendedFullLogLattice L S)),
        e (τ • x) = τ • e x :=
    extendedFullLogLatticeMulEquivProdInt_equivariant
      K L hS
  let hProduct :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S × ℤ)) σ :=
    ⟨herbrandH0Finite_of_equivariantMulEquiv e he,
      herbrandHMinusOneFinite_of_equivariantMulEquiv
        e he σ⟩
  let productH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ))) :=
    hProduct.1
  let productHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) σ) :=
    hProduct.2
  let hInteger :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L) (Multiplicative ℤ) σ :=
    ⟨trivialIntHerbrandH0Finite,
      trivialIntHerbrandHMinusOneFinite σ⟩
  let integerH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L) (Multiplicative ℤ)) :=
    hInteger.1
  let integerHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L) (Multiplicative ℤ) σ) :=
    hInteger.2
  let hLattice :=
    herbrandQuotientDefined_left_of_middle_right
      (fullLogLatticeProdIntIncl L S)
      (fullLogLatticeProdIntProj L S)
      (fullLogLatticeProdIntIncl_equivariant K L hS)
      (fullLogLatticeProdIntProj_equivariant K L hS)
      (fullLogLatticeProdInt_exact L S)
      (fullLogLatticeProdIntIncl_injective L S)
      (fullLogLatticeProdIntProj_surjective L S)
      σ hgen hProduct hInteger
  let latticeH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S))) :=
    hLattice.1
  let latticeHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) σ) :=
    hLattice.2
  have hMultiplicative :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) σ =
        herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := Multiplicative
              (SUnitGroup.fullLogLattice (K := L) S)) σ *
          herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := Multiplicative ℤ) σ :=
    herbrandQuotient_multiplicative_of_shortExact
      (fullLogLatticeProdIntIncl L S)
      (fullLogLatticeProdIntProj L S)
      (fullLogLatticeProdIntIncl_equivariant K L hS)
      (fullLogLatticeProdIntProj_equivariant K L hS)
      (fullLogLatticeProdInt_exact L S)
      (fullLogLatticeProdIntIncl_injective L S)
      (fullLogLatticeProdIntProj_surjective L S)
      σ hgen
  have hIntegerValue :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := Multiplicative ℤ) σ =
        (Fintype.card (L ≃ₐ[K] L) : ℚ) :=
    trivialInt_herbrandQuotient_eq_card σ
  have hExtendedProduct :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := Multiplicative
            (extendedFullLogLattice L S)) σ =
        herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ)) σ := by
    exact
      herbrandQuotient_eq_of_equivariantMulEquiv
        e he σ
  refine ⟨hLattice, ?_⟩
  have hcard :
      (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 := by
    exact_mod_cast
      (Fintype.card_ne_zero :
        Fintype.card (L ≃ₐ[K] L) ≠ 0)
  rw [eq_div_iff hcard]
  calc
    @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S))
          _ _ _ _ σ hLattice.1 hLattice.2 *
        (Fintype.card (L ≃ₐ[K] L) : ℚ) =
        @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S × ℤ))
          _ _ _ _ σ hProduct.1 hProduct.2 := by
      rw [← hIntegerValue]
      exact hMultiplicative.symm
    _ =
        @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S))
          _ _ _ _ σ hExtended.1 hExtended.2 :=
      hExtendedProduct.symm
    _ =
        ∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ) :=
      hExtendedValue

end LogLatticeHerbrand

section ActualSUnitHerbrand

theorem sUnit_herbrandQuotient_eq_stabilizerProduct_div_card
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _sUnitAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S) :=
      sUnitMulDistribMulAction K L S hS
    letI _orbitFintype :
        Fintype
          (MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S)) :=
      Fintype.ofFinite _
    letI _stabilizerFintype :
        ∀ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          Fintype (permutationOrbitStabilizer ω) :=
      fun _ => Fintype.ofFinite _
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S)
          _ _ _ _ σ h.1 h.2 =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let sUnitAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup (K := L) S) :=
    sUnitMulDistribMulAction K L S hS
  let latticeAction :
      DistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup.fullLogLattice (K := L) S) :=
    fullLogLatticeDistribMulAction K L S hS
  let latticeMultiplicativeAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (Multiplicative
          (SUnitGroup.fullLogLattice (K := L) S)) :=
    multiplicativeDistribMulAction
  let orbitFintype :
      Fintype
        (MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S)) :=
    Fintype.ofFinite _
  let stabilizerFintype :
      ∀ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S),
        Fintype (permutationOrbitStabilizer ω) :=
    fun _ => Fintype.ofFinite _
  let torsionAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (CommGroup.torsion
          (SUnitGroup (K := L) S)) :=
    stableSubgroupMulDistribMulAction
      (CommGroup.torsion
        (SUnitGroup (K := L) S))
      (sUnitTorsion_stable K L hS)
  let torsionFinite :
      Finite
        (CommGroup.torsion
          (SUnitGroup (K := L) S)) :=
    sUnitTorsionFinite L S
  obtain ⟨hLattice, hLatticeValue⟩ :=
    fullLogLattice_herbrandQuotient_eq_stabilizerProduct_div_card
      K L hS σ hgen
  let latticeH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S))) :=
    hLattice.1
  let latticeHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S)) σ) :=
    hLattice.2
  let hTorsion :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (CommGroup.torsion
          (SUnitGroup (K := L) S)) σ :=
    ⟨inferInstance, inferInstance⟩
  let torsionH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (CommGroup.torsion
            (SUnitGroup (K := L) S))) :=
    hTorsion.1
  let torsionHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (CommGroup.torsion
            (SUnitGroup (K := L) S)) σ) :=
    hTorsion.2
  let hSUnit :=
    herbrandQuotientDefined_middle_of_left_right
      (CommGroup.torsion
        (SUnitGroup (K := L) S)).subtype
      (sUnitFullLogMulHom L S)
      (stableSubgroup_subtype_equivariant
        (CommGroup.torsion
          (SUnitGroup (K := L) S))
        (sUnitTorsion_stable K L hS))
      (sUnitFullLogMulHom_equivariant K L hS)
      (sUnitTorsion_fullLog_exact L S)
      (CommGroup.torsion
        (SUnitGroup (K := L) S)).subtype_injective
      (sUnitFullLogMulHom_surjective L S)
      σ hgen hTorsion hLattice
  let sUnitH0Finite :
      Finite
        (HerbrandH0
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S)) :=
    hSUnit.1
  let sUnitHMinusOneFinite :
      Finite
        (HerbrandHMinusOne
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S) σ) :=
    hSUnit.2
  have hMultiplicative :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := SUnitGroup (K := L) S) σ =
        herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := CommGroup.torsion
              (SUnitGroup (K := L) S)) σ *
          herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := Multiplicative
              (SUnitGroup.fullLogLattice (K := L) S)) σ :=
    herbrandQuotient_multiplicative_of_shortExact
      (CommGroup.torsion
        (SUnitGroup (K := L) S)).subtype
      (sUnitFullLogMulHom L S)
      (stableSubgroup_subtype_equivariant
        (CommGroup.torsion
          (SUnitGroup (K := L) S))
        (sUnitTorsion_stable K L hS))
      (sUnitFullLogMulHom_equivariant K L hS)
      (sUnitTorsion_fullLog_exact L S)
      (CommGroup.torsion
        (SUnitGroup (K := L) S)).subtype_injective
      (sUnitFullLogMulHom_surjective L S)
      σ hgen
  have hTorsionValue :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := CommGroup.torsion
            (SUnitGroup (K := L) S)) σ = 1 :=
    herbrandQuotient_eq_one_of_finite_module
      σ hgen
  refine ⟨hSUnit, ?_⟩
  calc
    @herbrandQuotient
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S)
          _ _ _ _ σ hSUnit.1 hSUnit.2 =
        @herbrandQuotient
            (L ≃ₐ[K] L)
            (CommGroup.torsion
              (SUnitGroup (K := L) S))
            _ _ _ _ σ hTorsion.1 hTorsion.2 *
          @herbrandQuotient
            (L ≃ₐ[K] L)
            (Multiplicative
              (SUnitGroup.fullLogLattice (K := L) S))
            _ _ _ _ σ hLattice.1 hLattice.2 :=
      hMultiplicative
    _ =
        @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (SUnitGroup.fullLogLattice (K := L) S))
          _ _ _ _ σ hLattice.1 hLattice.2 := by
      rw [hTorsionValue, one_mul]
    _ =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) :=
      hLatticeValue

end ActualSUnitHerbrand

section LocalDegreeInterpretation

omit [NumberField K] [NumberField L] in

theorem finitePlace_stabilizer_eq_idealStabilizer
    (P : HeightOneSpectrum (𝓞 L)) :
    letI _finitePlaceAction :=
      finitePlaceMulAction K L
    MulAction.stabilizer (L ≃ₐ[K] L) P =
      MulAction.stabilizer (L ≃ₐ[K] L) P.asIdeal := by
  let finitePlaceAction :=
    finitePlaceMulAction K L
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  change
    finitePlaceEquiv K L σ P = P ↔
      σ • P.asIdeal = P.asIdeal
  rw [HeightOneSpectrum.ext_iff,
    finitePlaceEquiv_asIdeal,
    Ideal.pointwise_smul_def]
  change
    Ideal.map
          (NumberField.RingOfIntegers.mapAlgEquiv
            σ).toRingEquiv.toRingHom P.asIdeal =
        P.asIdeal ↔
      Ideal.map
          (MulSemiringAction.toRingHom
            (L ≃ₐ[K] L) (𝓞 L) σ) P.asIdeal =
        P.asIdeal
  have hhom :
      (NumberField.RingOfIntegers.mapAlgEquiv
          σ).toRingEquiv.toRingHom =
        MulSemiringAction.toRingHom
          (L ≃ₐ[K] L) (𝓞 L) σ := by
    ext x
    rfl
  rw [hhom]

noncomputable def finiteLogPlaceLocalDegree
    (P : HeightOneSpectrum (𝓞 L)) : ℕ :=
  let p := P.asIdeal.under (𝓞 K)
  p.ramificationIdxIn (𝓞 L) *
    p.inertiaDegIn (𝓞 L)

theorem finitePlace_stabilizer_card_eq_localDegree
    [IsGalois K L]
    (P : HeightOneSpectrum (𝓞 L)) :
    letI _finitePlaceAction :=
      finitePlaceMulAction K L
    Nat.card
        (MulAction.stabilizer (L ≃ₐ[K] L) P) =
      finiteLogPlaceLocalDegree K L P := by
  let finitePlaceAction :=
    finitePlaceMulAction K L
  rw [finitePlace_stabilizer_eq_idealStabilizer K L P]
  unfold finiteLogPlaceLocalDegree
  let p := P.asIdeal.under (𝓞 K)
  have hp : p ≠ ⊥ :=
    Ideal.under_ne_bot (𝓞 K) P.ne_bot
  let quotientFinite : Finite ((𝓞 K) ⧸ p) :=
    Ring.HasFiniteQuotients.finiteQuotient hp
  let residueFinite : Finite p.ResidueField :=
    inferInstance
  let residuePerfect : PerfectField p.ResidueField :=
    inferInstance
  exact
    Ideal.card_stabilizer_eq p P.asIdeal

theorem stableFinitePlace_stabilizer_card_eq_localDegree
    [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (v : S) :
    letI _stableAction :=
      stableFinitePlaceMulAction K L S hS
    Nat.card
        (MulAction.stabilizer (L ≃ₐ[K] L) v) =
      finiteLogPlaceLocalDegree K L v := by
  let stableAction :=
    stableFinitePlaceMulAction K L S hS
  let finitePlaceAction :=
    finitePlaceMulAction K L
  rw [show
    MulAction.stabilizer (L ≃ₐ[K] L) v =
        MulAction.stabilizer
          (L ≃ₐ[K] L)
          (v : HeightOneSpectrum (𝓞 L)) by
      ext σ
      simp only [MulAction.mem_stabilizer_iff]
      change
        (⟨finitePlaceEquiv K L σ v, _⟩ : S) = v ↔
          finitePlaceEquiv K L σ v = v
      exact Subtype.ext_iff]
  exact
    finitePlace_stabilizer_card_eq_localDegree
      K L v

noncomputable def logPlaceLocalDegree
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (q : SUnitGroup.LogPlace (K := L) S) : ℕ :=
  match q with
  | Sum.inl w =>
      if NumberField.InfinitePlace.IsUnramified K w
      then 1 else 2
  | Sum.inr v =>
      finiteLogPlaceLocalDegree K L v

theorem logPlace_stabilizer_card_eq_localDegree
    [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (q : SUnitGroup.LogPlace (K := L) S) :
    letI _logPlaceAction :=
      logPlaceMulAction K L S hS
    Nat.card
        (MulAction.stabilizer (L ≃ₐ[K] L) q) =
      logPlaceLocalDegree K L S q := by
  let stableAction :=
    stableFinitePlaceMulAction K L S hS
  let logPlaceAction :=
    logPlaceMulAction K L S hS
  cases q with
  | inl w =>
      unfold logPlaceLocalDegree
      rw [show
        MulAction.stabilizer
              (L ≃ₐ[K] L)
              (Sum.inl w :
                SUnitGroup.LogPlace (K := L) S) =
            MulAction.stabilizer (L ≃ₐ[K] L) w by
          ext σ
          simp only [MulAction.mem_stabilizer_iff]
          change Sum.inl (σ • w) = Sum.inl w ↔
            σ • w = w
          simp]
      exact
        NumberField.InfinitePlace.card_stabilizer
  | inr v =>
      unfold logPlaceLocalDegree
      rw [show
        MulAction.stabilizer
              (L ≃ₐ[K] L)
              (Sum.inr v :
                SUnitGroup.LogPlace (K := L) S) =
            MulAction.stabilizer (L ≃ₐ[K] L) v by
          ext σ
          simp only [MulAction.mem_stabilizer_iff]
          change Sum.inr (σ • v) = Sum.inr v ↔
            σ • v = v
          simp]
      exact
        stableFinitePlace_stabilizer_card_eq_localDegree
          K L hS v

theorem permutationOrbitStabilizer_card_eq_logPlaceLocalDegree
    [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    ∀ ω :
        MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S),
      Nat.card (permutationOrbitStabilizer ω) =
        logPlaceLocalDegree K L S ω.out := by
  dsimp only
  intro ω
  exact
    logPlace_stabilizer_card_eq_localDegree
      K L hS ω.out

theorem sUnit_herbrandQuotient_eq_localDegreeProduct_div_card
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _sUnitAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S) :=
      sUnitMulDistribMulAction K L S hS
    letI _orbitFintype :
        Fintype
          (MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S)) :=
      Fintype.ofFinite _
    letI _stabilizerFintype :
        ∀ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          Fintype (permutationOrbitStabilizer ω) :=
      fun _ => Fintype.ofFinite _
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S)
          _ _ _ _ σ h.1 h.2 =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (logPlaceLocalDegree K L S ω.out : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  dsimp only
  let ρ :=
    logPlacePermutationHom K L S hS
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) S) :=
    permutationMulAction ρ
  let sUnitAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup (K := L) S) :=
    sUnitMulDistribMulAction K L S hS
  let orbitFintype :
      Fintype
        (MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S)) :=
    Fintype.ofFinite _
  let stabilizerFintype :
      ∀ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S),
        Fintype (permutationOrbitStabilizer ω) :=
    fun _ => Fintype.ofFinite _
  obtain ⟨hSUnit, hSUnitValue⟩ :=
    sUnit_herbrandQuotient_eq_stabilizerProduct_div_card
      K L hS σ hgen
  refine ⟨hSUnit, ?_⟩
  calc
    @herbrandQuotient
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) S)
          _ _ _ _ σ hSUnit.1 hSUnit.2 =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) :=
      hSUnitValue
    _ =
        (∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (logPlaceLocalDegree K L S ω.out : ℚ)) /
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
      congr 1
      apply Finset.prod_congr rfl
      intro ω _
      norm_cast
      rw [← Nat.card_eq_fintype_card]
      exact
        permutationOrbitStabilizer_card_eq_logPlaceLocalDegree
          K L hS ω

end LocalDegreeInterpretation
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerThetaFixed
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

private noncomputable local instance (priority := 50)
    padicCompletedThetaFixedWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

private noncomputable local instance
    padicCompletedThetaFixedTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

private noncomputable local instance
    padicCompletedThetaFixedTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

private noncomputable local instance
    padicCompletedThetaFixedTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private theorem padicCompletedThetaFixedEvaluation_eq_of_point_eq
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x y : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) :
    padicCompletedLevelPowerSeriesEval p n x hx =
      padicCompletedLevelPowerSeriesEval p n y hy := by
  subst y
  rfl

theorem padicCompletedDiagonalFrobenius_multiplicativeUnitAction
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let r :=
      padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
    let x := padicCompletedMultiplicativePrimitivePoint p n
    let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (r x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (u : (padicLocalField p).valuationSubring) =
      x := by
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  have hpoint :
      r x =
        padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n := by
    simpa only [r, x] using
      padicCompletedUnitFrobeniusIntegerEquiv_multiplicativePrimitivePoint
        p n u⁻¹
  have htransport :=
    DFunLike.congr_fun
      (padicCompletedThetaFixedEvaluation_eq_of_point_eq p n
        (r x)
        (padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (padicCompletedMultiplicativePrimitivePointUnitAction_hasEval
          p u⁻¹ n)
        hpoint)
      (padicCompletedMultiplicativeUnitEndomorphism p u)
  calc
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (r x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (u : (padicLocalField p).valuationSubring) =
      padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n)
        (padicCompletedMultiplicativePrimitivePointUnitAction_hasEval
          p u⁻¹ n)
        (u : (padicLocalField p).valuationSubring) := by
      simpa only [padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue] using
        htransport
    _ = x := by
      simpa only [x, hx,
        padicCompletedMultiplicativePrimitivePointUnitAction,
        padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue] using
        (padicCompletedMultiplicativeScalarEndomorphismValue_unit_after_inverse
          p n
          (padicCompletedMultiplicativePrimitivePoint p n)
          (padicCompletedMultiplicativePrimitivePoint_hasEval p n) u)

theorem
    padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobeniusInteger
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
        (padicChangedUniformizerThetaValue p u n) =
      padicChangedUniformizerThetaValue p u n := by
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let rx := r x
  let hrx :=
    padicCompletedUnitFrobeniusIntegerEquiv_hasEval
      p n u⁻¹ x hx
  let U := padicCompletedMultiplicativeUnitEndomorphism p u
  let xBack :=
    padicCompletedLevelPowerSeriesEval p n rx hrx U
  let hxBack :=
    padicCompletedLevelPowerSeriesEval_hasEval p n rx hrx U
      (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u)
  let Θ := padicChangedUniformizerIntertwiner p u
  have hsemi :=
    padicCompletedUnitFrobeniusIntegerEquiv_evaluation
      p n u⁻¹ x hx Θ
  have hfrobenius :=
    padicChangedUniformizerIntertwiner_frobenius_evaluation
      p u n rx hrx
  have hpoint : xBack = x := by
    change
      padicCompletedMultiplicativeScalarEndomorphismValue p n rx hrx
          (u : (padicLocalField p).valuationSubring) =
        x
    simpa only [r, x, hx, rx, hrx] using
      (padicCompletedDiagonalFrobenius_multiplicativeUnitAction p u n)
  have hevaluation :
      padicCompletedLevelPowerSeriesEval p n xBack hxBack Θ =
        padicCompletedLevelPowerSeriesEval p n x hx Θ :=
    DFunLike.congr_fun
      (padicCompletedThetaFixedEvaluation_eq_of_point_eq
        p n xBack x hxBack hx hpoint) Θ
  change
    r (padicCompletedLevelPowerSeriesEval p n x hx Θ) =
      padicCompletedLevelPowerSeriesEval p n x hx Θ
  calc
    _ =
        padicCompletedLevelPowerSeriesEval p n rx hrx
          (PowerSeries.map WittVector.frobenius Θ) := by
      simpa only [r, x, hx, rx, hrx, Θ] using hsemi
    _ = padicCompletedLevelPowerSeriesEval p n xBack hxBack Θ := by
      simpa only [xBack, hxBack, U, Θ] using hfrobenius
    _ = padicCompletedLevelPowerSeriesEval p n x hx Θ :=
      hevaluation

theorem
    padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
        ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) =
      ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) := by
  simpa only [padicCompletedUnitFrobeniusIntegerEquiv_coe] using
    congrArg
      (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
        (z : padicCompletedLevelField p n))
      (padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobeniusInteger
        p u n)

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedStandardLevelTransport
section
noncomputable section

open scoped PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

noncomputable local instance
    padicStandardLevelTransportCoefficientUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicLocalField p).valuationSubring :=
  ⊥

noncomputable local instance
    padicStandardLevelTransportCoefficientTopologicalSpace
    (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (padicLocalField p).valuationSubring :=
  ⊥

noncomputable local instance (priority := 50)
    padicStandardLevelTransportWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

noncomputable local instance
    padicStandardLevelTransportSourceWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring where
  i :=
    (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
    ).maximalIdeal

noncomputable local instance
    padicStandardLevelTransportTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

noncomputable local instance
    padicStandardLevelTransportSourceUniformSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    UniformSpace
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring :=
  WithIdeal.instUniformSpace _

noncomputable local instance
    padicStandardLevelTransportSourceTopologicalSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    TopologicalSpace
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring :=
  (padicStandardLevelTransportSourceUniformSpace p n).toTopologicalSpace

noncomputable local instance
    padicStandardLevelTransportSourceCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring := by
  let source :=
    standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  have hadic : IsAdic source.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp source.isAdicComplete).1

noncomputable local instance
    padicStandardLevelTransportSourceT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring := by
  let source :=
    standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  have hadic : IsAdic source.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp source.isAdicComplete).2

noncomputable local instance
    padicStandardLevelTransportTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    padicStandardLevelTransportTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

noncomputable def padicStandardLevelIntegerEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let source := standardLubinTateLevelCompleteDVF hπ n
  let A := padicCompletedUnramifiedCompleteDVF p
  let E := padicCompletedLevelField p n
  let target := padicCompletedLevelCompleteDVF p n
  let ι : L →ₐ[ℚ_[p]] E := padicStandardLevelEmbedding p n
  letI : F.valuation.HasExtension source.valuation :=
    standardLubinTateLevelCompleteDVF_hasExtension
      (F := padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  letI : Algebra F.valuationSubring source.valuationSubring :=
    Valuation.HasExtension.instAlgebra_valuationSubring
      (padicLocalField p).valuation
      (standardLubinTateLevelCompleteDVF
        (F := padicLocalField p)
        (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n).valuation
  letI : IsScalarTower F.valuationSubring source.valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsIntegralClosure
      source.valuationSubring F.valuationSubring L :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  letI : IsScalarTower A.valuationSubring target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsIntegralClosure
      target.valuationSubring A.valuationSubring E :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  let f : source.valuationSubring →+* E :=
    ι.toRingHom.comp source.valuation.valuationSubring.subtype
  apply RingHom.codRestrict f target.valuation.valuationSubring
  intro x
  have hxIntegral :
      IsIntegral F.valuationSubring (x.val : L) :=
    (IsIntegralClosure.isIntegral_iff
      (A := source.valuationSubring)
      (R := F.valuationSubring)
      (B := L)).2 ⟨x, rfl⟩
  have hcomp :
      (algebraMap A.valuationSubring E).comp
          (padicCompletedUnramifiedIntegerMap p) =
        ι.toRingHom.comp (algebraMap F.valuationSubring L) := by
    ext a
    simp only [RingHom.comp_apply]
    change
      algebraMap (padicCompletedUnramifiedField p) E
          ((padicCompletedUnramifiedIntegerMap p a :
            A.valuationSubring) :
              padicCompletedUnramifiedField p) =
        ι (algebraMap ℚ_[p] L (a : ℚ_[p]))
    rw [padicCompletedUnramifiedIntegerMap_coe]
    calc
      algebraMap (padicCompletedUnramifiedField p) E
          (algebraMap ℚ_[p]
            (padicCompletedUnramifiedField p) (a : ℚ_[p])) =
          algebraMap ℚ_[p] E (a : ℚ_[p]) :=
        (IsScalarTower.algebraMap_apply ℚ_[p]
          (padicCompletedUnramifiedField p) E (a : ℚ_[p])).symm
      _ = ι (algebraMap ℚ_[p] L (a : ℚ_[p])) :=
        (ι.commutes (a : ℚ_[p])).symm
  have hxMappedIntegral :
      IsIntegral A.valuationSubring (ι (x.val : L)) :=
    IsIntegral.map_of_comp_eq
      (padicCompletedUnramifiedIntegerMap p)
      ι.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := A.valuationSubring)
        (B := E)).1 hxMappedIntegral with
    ⟨z, hz⟩
  change target.valuation (ι (x.val : L)) ≤ 1
  rw [← hz]
  exact z.property

@[simp]
theorem padicStandardLevelIntegerEmbedding_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring) :
    ((padicStandardLevelIntegerEmbedding p n x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        padicStandardLevelEmbedding p n
          (x.val :
            standardLubinTateLevelField
              (padicMultiplicativeLubinTateSeries_isUniformizer p) n) := by
  rfl

@[simp]
theorem padicStandardLevelIntegerEmbedding_apply_primitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTatePrimitivePointInteger hπ n) =
      padicCompletedPrimitiveRootInteger p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  apply Subtype.ext
  rw [padicStandardLevelIntegerEmbedding_coe,
    padicCompletedPrimitiveRootInteger_coe]
  have hpoint := congrArg (padicStandardLevelEmbedding p n)
    (standardLubinTatePrimitivePointInteger_coe
      (F := padicLocalField p) hπ n)
  exact hpoint.trans (padicStandardLevelEmbedding_apply_gen p n)

theorem padicStandardLevelIntegerEmbedding_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (padicStandardLevelIntegerEmbedding p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let source := standardLubinTateLevelCompleteDVF hπ n
  let target := padicCompletedLevelCompleteDVF p n
  let f : source.valuationSubring →+* target.valuationSubring :=
    padicStandardLevelIntegerEmbedding p n
  have hmap :
      Ideal.map f source.maximalIdeal ≤ target.maximalIdeal := by
    rw [source.maximalIdeal_eq_span_uniformizer
      (standardLubinTatePrimitivePoint_isUniformizer hπ n),
      Ideal.map_span, Set.image_singleton, Ideal.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change
      padicStandardLevelIntegerEmbedding p n
          (standardLubinTatePrimitivePointInteger hπ n) ∈
        target.maximalIdeal
    rw [padicStandardLevelIntegerEmbedding_apply_primitivePoint]
    exact padicCompletedPrimitiveRootInteger_mem_maximalIdeal p n
  exact
    (WithIdeal.uniformContinuous_of_map_le (f := f) hmap).continuous

theorem padicStandardLevelIntegerEmbedding_comp_coefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    (padicStandardLevelIntegerEmbedding p n).comp
        (standardLubinTateLevelCoefficientHom hπ n) =
      padicCompletedLevelPadicIntegerCoefficientHom p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  ext a
  simp only [RingHom.comp_apply,
    padicStandardLevelIntegerEmbedding_coe,
    padicCompletedLevelPadicIntegerCoefficientHom_coe]
  change
    padicStandardLevelEmbedding p n
        (algebraMap ℚ_[p] L (a : ℚ_[p])) =
      algebraMap (padicCompletedUnramifiedField p) E
        (algebraMap ℚ_[p]
          (padicCompletedUnramifiedField p) (a : ℚ_[p]))
  rw [(padicStandardLevelEmbedding p n).commutes,
    ← IsScalarTower.algebraMap_apply ℚ_[p]
      (padicCompletedUnramifiedField p) E]

theorem padicCompletedLevelPowerSeriesEval_map_padicCoefficients
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicLocalField p).valuationSubring) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p) f) =
      PowerSeries.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x f := by
  have hpadic :
      Continuous (padicCompletedLevelPadicIntegerCoefficientHom p n) :=
    continuous_of_discreteTopology
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom,
    PowerSeries.eval₂_eq_tsum
      (padicCompletedLevelWittCoefficientHom_continuous p n) hx,
    PowerSeries.eval₂_eq_tsum hpadic hx]
  apply tsum_congr
  intro d
  rw [PowerSeries.coeff_map]
  rfl

theorem padicStandardLevelIntegerEmbedding_powerSeriesEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicLocalField p).valuationSubring) :
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          n x hx f) =
      padicCompletedLevelPowerSeriesEval p n
        (padicStandardLevelIntegerEmbedding p n x)
        (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p) f) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let j := padicStandardLevelIntegerEmbedding p n
  have hraw :=
    congrFun
      (PowerSeries.comp_eval₂
        (φ := standardLubinTateLevelCoefficientHom hπ n)
        continuous_of_discreteTopology hx
        (padicStandardLevelIntegerEmbedding_continuous p n)) f
  have htransport :
      j
          (PowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n) x f) =
        PowerSeries.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (j x) f := by
    rw [← padicStandardLevelIntegerEmbedding_comp_coefficientHom p n]
    simpa only [Function.comp_apply] using hraw
  calc
    j
        (standardLubinTateLevelPowerSeriesEval hπ n x hx f) =
        PowerSeries.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (j x) f := by
      simpa only [standardLubinTateLevelPowerSeriesEval,
        PowerSeries.coe_eval₂Hom] using htransport
    _ =
        padicCompletedLevelPowerSeriesEval p n (j x)
          (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
          (PowerSeries.map
            (padicValuationSubringToCompletedUnramifiedWittRing p) f) :=
      (padicCompletedLevelPowerSeriesEval_map_padicCoefficients
        p n (j x)
        (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
        f).symm

@[simp]
theorem
    padicStandardLevelIntegerEmbedding_apply_primitivePointUnitAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTatePrimitivePointIntegerAction hπ n u) =
      padicCompletedStandardPrimitivePointUnitAction p n u := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  have h :=
    padicStandardLevelIntegerEmbedding_powerSeriesEval p n
      (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePointInteger_hasEval hπ n)
      (standardLubinTateEndomorphism hπ
        (u : (padicLocalField p).valuationSubring))
  simpa only [
    standardLubinTatePrimitivePointIntegerAction,
    standardLubinTateEndomorphismValue,
    standardLubinTateEndomorphismEvalAt,
    padicCompletedStandardPrimitivePointUnitAction,
    padicCompletedStandardScalarEndomorphismValue,
    padicCompletedStandardScalarEndomorphism,
    padicStandardLevelIntegerEmbedding_apply_primitivePoint] using h

theorem padicStandardUnitParameterLevelRoot_class
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    standardLubinTateUnitParameterLevelRoot F hπ n
        (standardLubinTateUnitParameterClass F n u) =
      standardLubinTatePrimitiveLevelAction hπ n u := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  apply Subtype.ext
  exact (standardLubinTateUnitParameterLevelRoot_coe F hπ n
    (standardLubinTateUnitParameterClass F n u)).trans
      ((standardLubinTateUnitParameterRoot_class F hπ n u).trans
        (standardLubinTatePrimitiveLevelAction_coe
          (F := F) hπ n u).symm)

@[simp]
theorem
    padicCompletedStandardPrimitivePointUnitAction_eq_unitParameterRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        padicCompletedUnitParameterRoot p n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let source := standardLubinTateLevelCompleteDVF hπ n
  calc
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        ((padicStandardLevelIntegerEmbedding p n
            (standardLubinTatePrimitivePointIntegerAction hπ n u) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) := by
      rw [
        padicStandardLevelIntegerEmbedding_apply_primitivePointUnitAction]
    _ =
        padicStandardLevelEmbedding p n
          ((standardLubinTatePrimitivePointIntegerAction hπ n u :
            source.valuationSubring).val :
              standardLubinTateLevelField hπ n) := by
      rw [padicStandardLevelIntegerEmbedding_coe]
    _ =
        padicStandardLevelEmbedding p n
          (standardLubinTateUnitParameterLevelRoot
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)) := by
      congr 1
      change
        standardLubinTatePrimitiveLevelAction hπ n u =
          standardLubinTateUnitParameterLevelRoot
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)
      exact (padicStandardUnitParameterLevelRoot_class p n u).symm
    _ =
        padicCompletedUnitParameterRoot p n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) :=
      rfl

theorem padicCompletedUnitFrobeniusLiftEquiv_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  let ι : L →ₐ[ℚ_[p]] E := padicStandardLevelEmbedding p n
  let δ : E →ₐ[ℚ_[p]] E :=
    { toRingHom :=
        (padicCompletedUnitFrobeniusLiftEquiv p n u).toRingHom
      commutes' := by
        intro b
        change
          padicCompletedUnitFrobeniusLiftEquiv p n u
              (algebraMap (padicCompletedUnramifiedField p) E
                (algebraMap ℚ_[p]
                  (padicCompletedUnramifiedField p) b)) =
            algebraMap (padicCompletedUnramifiedField p) E
              (algebraMap ℚ_[p]
                (padicCompletedUnramifiedField p) b)
        rw [padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
          (padicCompletedUnramifiedFrobenius p).commutes] }
  let σ : L ≃ₐ[ℚ_[p]] L :=
    standardLubinTateUnitParameterAlgEquiv
      (padicLocalField p) hπ n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u)
  have hintertwine : δ.comp ι = ι.comp σ.toAlgHom := by
    apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u
          (padicStandardLevelEmbedding p n
            (standardLubinTateLevelPowerBasis hπ n).gen) =
        padicStandardLevelEmbedding p n
          (standardLubinTateUnitParameterAlgEquiv
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)
            (standardLubinTateLevelPowerBasis hπ n).gen)
    rw [padicStandardLevelEmbedding_apply_gen,
      padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot]
    have hgen := congrArg (padicStandardLevelEmbedding p n)
      (standardLubinTateUnitParameterAlgEquiv_apply_gen
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass (padicLocalField p) n u))
    exact (padicCompletedStandardPrimitivePointUnitAction_eq_unitParameterRoot
      p n u).trans hgen.symm
  exact DFunLike.congr_fun hintertwine x

theorem padicCompletedUnitFrobeniusLiftEquiv_symm_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        ((standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u)).symm x) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [
    (padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply,
    padicCompletedUnitFrobeniusLiftEquiv_standardLevelEmbedding,
    (standardLubinTateUnitParameterAlgEquiv
      (padicLocalField p)
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u)).apply_symm_apply]

theorem
    padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹).symm
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  rw [
    padicCompletedUnitFrobeniusLiftEquiv_symm_standardLevelEmbedding]
  have hclass :
      standardLubinTateUnitParameterClass
          (padicLocalField p) n u⁻¹ =
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u)⁻¹ :=
    (standardLubinTateUnitParameterClass
      (padicLocalField p) n).map_inv u
  have hparameter :
      standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u⁻¹) =
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u))⁻¹ := by
    change
      standardLubinTateUnitParameterEquivGal
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u⁻¹) =
        (standardLubinTateUnitParameterEquivGal
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u))⁻¹
    rw [hclass,
      (standardLubinTateUnitParameterEquivGal
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).map_inv]
  rw [hparameter]
  rfl

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerFixedField
section
noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

noncomputable def padicCompletedChangedUniformizerFrobeniusAlgEquiv
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedLevelField p n ≃ₐ[ℚ_[p]]
      padicCompletedLevelField p n :=
  AlgEquiv.ofRingEquiv
    (f := padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹) (by
    intro b
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          (algebraMap (padicCompletedUnramifiedField p)
            (padicCompletedLevelField p n)
            (algebraMap ℚ_[p]
              (padicCompletedUnramifiedField p) b)) =
        algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n)
          (algebraMap ℚ_[p]
            (padicCompletedUnramifiedField p) b)
    rw [padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
      (padicCompletedUnramifiedFrobenius p).commutes])

@[simp]
theorem padicCompletedChangedUniformizerFrobeniusAlgEquiv_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedLevelField p n) :
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x =
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹ x :=
  rfl

noncomputable def padicCompletedChangedUniformizerFrobeniusSubgroup
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup
      (padicCompletedLevelField p n ≃ₐ[ℚ_[p]]
        padicCompletedLevelField p n) :=
  Subgroup.zpowers
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)

noncomputable def padicCompletedChangedUniformizerFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  IntermediateField.fixedField
    (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)

theorem padicChangedUniformizerThetaValue_mem_completedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) ∈
      padicCompletedChangedUniformizerFixedField p u n := by
  rw [padicCompletedChangedUniformizerFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      (((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)) ∈
        MulAction.fixedBy
          (padicCompletedLevelField p n)
          (padicCompletedChangedUniformizerFrobeniusAlgEquiv
            p u n) := by
    rw [MulAction.mem_fixedBy]
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n) =
        _
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  exact MulAction.mem_fixedBy_zpow hfixed j

theorem padicChangedUniformizerLevelEmbedding_mem_completedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x :
      standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) :
    padicChangedUniformizerLevelEmbedding p u n x ∈
      padicCompletedChangedUniformizerFixedField p u n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  let ι : L →ₐ[ℚ_[p]] E :=
    padicChangedUniformizerLevelEmbedding p u n
  let δ : E ≃ₐ[ℚ_[p]] E :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  have hintertwine : δ.toAlgHom.comp ι = ι := by
    apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
    change
      δ (ι (standardLubinTateLevelPowerBasis hπ n).gen) =
        ι (standardLubinTateLevelPowerBasis hπ n).gen
    rw [show
      ι (standardLubinTateLevelPowerBasis hπ n).gen =
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) by
          exact padicChangedUniformizerLevelEmbedding_apply_gen p u n]
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  rw [padicCompletedChangedUniformizerFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      ι x ∈ MulAction.fixedBy E δ := by
    rw [MulAction.mem_fixedBy]
    exact DFunLike.congr_fun hintertwine x
  exact MulAction.mem_fixedBy_zpow hfixed j

noncomputable def padicChangedUniformizerLevelToCompletedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n
      →ₐ[ℚ_[p]]
        padicCompletedChangedUniformizerFixedField p u n :=
  (padicChangedUniformizerLevelEmbedding p u n).codRestrict
    (padicCompletedChangedUniformizerFixedField p u n).toSubalgebra
    (padicChangedUniformizerLevelEmbedding_mem_completedFixedField
      p u n)

@[simp]
theorem padicChangedUniformizerLevelToCompletedFixedField_apply_gen
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    padicChangedUniformizerLevelToCompletedFixedField p u n
        (standardLubinTateLevelPowerBasis hπ n).gen =
      ⟨((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n),
        padicChangedUniformizerThetaValue_mem_completedFixedField
          p u n⟩ := by
  apply Subtype.ext
  exact padicChangedUniformizerLevelEmbedding_apply_gen p u n

theorem padicCompletedChangedUniformizerFrobenius_fixed_mem_adjoin_theta
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedLevelField p n)
    (hx :
      padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x = x) :
    x ∈ IntermediateField.adjoin ℚ_[p]
      ({((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)} :
        Set (padicCompletedLevelField p n)) := by
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let φ := padicCompletedUnramifiedFrobenius p
  let δ :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  let y : E :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) : E)
  let pb : PowerBasis A E :=
    padicChangedUniformizerThetaPowerBasis p u n
  let S : IntermediateField ℚ_[p] E :=
    IntermediateField.adjoin ℚ_[p] ({y} : Set E)
  have hδCoeff (c : A) :
      δ (algebraMap A E c) =
        algebraMap A E (φ c) := by
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          (algebraMap A E c) =
        algebraMap A E
          (padicCompletedUnramifiedFrobenius p c)
    exact
      padicCompletedUnitFrobeniusLiftEquiv_algebraMap p n u⁻¹ c
  have hδY : δ y = y := by
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) : E) =
        _
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  have hδBasis (i : Fin pb.dim) :
      δ (pb.basis i) = pb.basis i := by
    rw [pb.coe_basis, map_pow, show pb.gen = y by
      exact padicChangedUniformizerThetaPowerBasis_gen p u n, hδY]
  have hsemisum :
      (∑ i : Fin pb.dim, φ (pb.basis.repr x i) • pb.basis i) =
        x := by
    calc
      (∑ i : Fin pb.dim, φ (pb.basis.repr x i) • pb.basis i) =
          δ (∑ i : Fin pb.dim,
            pb.basis.repr x i • pb.basis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          hδCoeff, hδBasis]
      _ = δ x := by rw [pb.basis.sum_repr]
      _ = x := hx
  have hcoeff (i : Fin pb.dim) :
      φ (pb.basis.repr x i) = pb.basis.repr x i := by
    have hrepr := congrArg pb.basis.repr hsemisum
    have hi := congrArg (fun c ↦ c i) hrepr
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single', mul_one] at hi
    rw [Finsupp.finsetSum_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Finsupp.single_eq_same] using hi
    · intro j hj hji
      exact Finsupp.single_eq_of_ne hji.symm
    · simp
  change x ∈ S
  rw [← pb.basis.sum_repr x]
  apply S.sum_mem
  intro i hi
  rw [pb.coe_basis, Algebra.smul_def]
  apply S.mul_mem
  · obtain ⟨c, hc⟩ :=
      (padicCompletedUnramifiedFrobenius_fixed_iff
        p (pb.basis.repr x i)).1 (hcoeff i)
    change algebraMap A E (pb.basis.repr x i) ∈ S
    rw [← hc, ← IsScalarTower.algebraMap_apply ℚ_[p] A E]
    exact S.algebraMap_mem c
  · have hgen : pb.gen ∈ S := by
      rw [show pb.gen = y by
        exact padicChangedUniformizerThetaPowerBasis_gen p u n]
      exact IntermediateField.mem_adjoin_simple_self ℚ_[p] y
    simpa using S.pow_mem hgen i.val

theorem padicCompletedChangedUniformizerFixedField_eq_adjoin_theta
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n =
      IntermediateField.adjoin ℚ_[p]
        ({((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) := by
  apply le_antisymm
  · intro x hx
    apply
      padicCompletedChangedUniformizerFrobenius_fixed_mem_adjoin_theta
        p u n x
    change x ∈ IntermediateField.fixedField
      (padicCompletedChangedUniformizerFrobeniusSubgroup p u n) at hx
    exact
      (IntermediateField.mem_fixedField_iff
        (H := padicCompletedChangedUniformizerFrobeniusSubgroup
          p u n) x).1 hx
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)
        (Subgroup.mem_zpowers _)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact
      padicChangedUniformizerThetaValue_mem_completedFixedField p u n

theorem padicChangedUniformizerThetaValue_isIntegral_padicBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegral ℚ_[p]
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  refine
    ⟨standardLubinTatePrimitivePolynomialOverField
        (padicLocalField p) πu n,
      standardLubinTatePrimitivePolynomialOverField_monic
        (padicLocalField p) πu n, ?_⟩
  rw [← Polynomial.eval_map]
  exact padicChangedUniformizerThetaValue_field_isRoot p u n

theorem padicChangedUniformizerThetaValue_minpoly_padicBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    minpoly ℚ_[p]
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) =
      standardLubinTatePrimitivePolynomialOverField
        (padicLocalField p)
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let P :=
    standardLubinTatePrimitivePolynomialOverField
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n
  have hroot :
      Polynomial.aeval
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n) P =
        0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact padicChangedUniformizerThetaValue_field_isRoot p u n
  have hmin :=
    minpoly.eq_of_irreducible
      (standardLubinTatePrimitivePolynomialOverField_irreducible
        hπ n) hroot
  rw [(standardLubinTatePrimitivePolynomialOverField_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldAlgebra
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  Subalgebra.algebra
    (padicCompletedChangedUniformizerFixedField p u n).toSubalgebra

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldSMul
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    SMul ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  @Algebra.toSMul _ _ _ _
    (padicCompletedChangedUniformizerFixedFieldAlgebra p u n)

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldModule
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Module ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  @Algebra.toModule _ _ _ _
    (padicCompletedChangedUniformizerFixedFieldAlgebra p u n)

theorem padicCompletedChangedUniformizerFixedField_finrank
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Module.finrank ℚ_[p]
        (padicCompletedChangedUniformizerFixedField p u n) =
      (p - 1) * p ^ n := by
  let y : padicCompletedLevelField p n :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)
  let S := IntermediateField.adjoin ℚ_[p] ({y} :
    Set (padicCompletedLevelField p n))
  let SAlgebra : Algebra ℚ_[p] S :=
    Subalgebra.algebra S.toSubalgebra
  let SSMul : SMul ℚ_[p] S :=
    @Algebra.toSMul _ _ _ _ SAlgebra
  let SModule : Module ℚ_[p] S :=
    @Algebra.toModule _ _ _ _ SAlgebra
  have hfield :
      padicCompletedChangedUniformizerFixedField p u n = S :=
    padicCompletedChangedUniformizerFixedField_eq_adjoin_theta p u n
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  calc
    Module.finrank ℚ_[p]
        (padicCompletedChangedUniformizerFixedField p u n) =
      Module.finrank ℚ_[p] S :=
        (IntermediateField.equivOfEq hfield).toLinearEquiv.finrank_eq
    _ = (p - 1) * p ^ n := by
      dsimp only [S, y]
      rw [IntermediateField.adjoin.finrank
          (padicChangedUniformizerThetaValue_isIntegral_padicBase
            p u n),
        padicChangedUniformizerThetaValue_minpoly_padicBase,
        standardLubinTatePrimitivePolynomialOverField_natDegree,
        hcard]

noncomputable def padicChangedUniformizerLevelEquivCompletedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n
      ≃ₐ[ℚ_[p]]
        padicCompletedChangedUniformizerFixedField p u n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let f :=
    padicChangedUniformizerLevelToCompletedFixedField p u n
  letI : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  letI : FiniteDimensional ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
    FiniteDimensional.of_finrank_pos (by
      rw [padicCompletedChangedUniformizerFixedField_finrank]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
        (Nat.pow_pos (Fact.out : p.Prime).pos))
  apply AlgEquiv.ofBijective f
  refine ⟨f.injective, ?_⟩
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  have hdim :
      Module.finrank ℚ_[p]
          (standardLubinTateLevelField hπ n) =
        Module.finrank ℚ_[p]
          (padicCompletedChangedUniformizerFixedField p u n) := by
    rw [standardLubinTateLevelField_finrank,
      padicCompletedChangedUniformizerFixedField_finrank, hcard]
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hdim).mp f.injective

@[simp]
theorem
    padicChangedUniformizerLevelEquivCompletedFixedField_apply_generator
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicChangedUniformizerLevelEquivCompletedFixedField p u n
        (standardLubinTateChangedLevelGenerator
          (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) =
      ⟨((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n),
        padicChangedUniformizerThetaValue_mem_completedFixedField
          p u n⟩ := by
  simp only [padicChangedUniformizerLevelEquivCompletedFixedField]
  exact
    padicChangedUniformizerLevelToCompletedFixedField_apply_gen p u n

noncomputable def padicCompletedChangedUniformizerPrimeElement
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n :=
  ⟨((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n),
    padicChangedUniformizerThetaValue_mem_completedFixedField
      p u n⟩

theorem
    padicCompletedChangedUniformizerPrimeElement_eq_equiv_generator
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerPrimeElement p u n =
      padicChangedUniformizerLevelEquivCompletedFixedField p u n
        (standardLubinTateChangedLevelGenerator
          (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) := by
  rw [
    padicChangedUniformizerLevelEquivCompletedFixedField_apply_generator]
  rfl

theorem padicCompletedChangedUniformizer_norm_neg_primeElement
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra.norm ℚ_[p]
        (-padicCompletedChangedUniformizerPrimeElement p u n) =
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u :
          ℚ_[p]) := by
  rw [
    padicCompletedChangedUniformizerPrimeElement_eq_equiv_generator,
    ← map_neg, Algebra.norm_eq_of_algEquiv]
  exact
    standardLubinTateChanged_norm_neg_levelGenerator
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u n

end LubinTate

end
end


-- ValuedFieldTheory.Ramification.Herbrand.Function
section
noncomputable section

universe u

namespace RamificationTheory.DiscreteValuationField
namespace AntitoneNormalSubgroupFiltration

variable {G : Type u} [Group G] [Finite G]
variable (F : AntitoneNormalSubgroupFiltration G)

local instance subgroupFintype (H : Subgroup G) : Fintype H :=
  Fintype.ofFinite H

local instance subgroupMembershipDecidable (H : Subgroup G) (x : G) :
    Decidable (x ∈ H) :=
  Classical.propDecidable _

noncomputable def herbrandSlope (i : ℕ) : ℝ :=
  (Nat.card (F.lower (i + 1)) : ℝ) / Nat.card (F.lower 0)

noncomputable def herbrandValueNat (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (herbrandSlope F) i

omit [Finite G] in

@[simp] theorem herbrandValueNat_zero : (herbrandValueNat F) 0 = 0 := by
  simp [herbrandValueNat]

omit [Finite G] in

theorem herbrandValueNat_succ (n : ℕ) :
    (herbrandValueNat F) (n + 1) =
      (herbrandValueNat F) n + (herbrandSlope F) n := by
  simp [herbrandValueNat, Finset.sum_range_succ]

theorem herbrandSlope_pos (i : ℕ) :
    0 < (herbrandSlope F) i := by
  have hi : 0 < Nat.card (F.lower (i + 1)) := Finite.card_pos
  have h0 : 0 < Nat.card (F.lower 0) := Finite.card_pos
  exact div_pos (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr h0)

theorem herbrandSlope_nonneg (i : ℕ) :
    0 ≤ (herbrandSlope F) i :=
  ((herbrandSlope_pos F) i).le

theorem one_div_card_le_herbrandSlope (i : ℕ) :
    (1 : ℝ) / Nat.card (F.lower 0) ≤ (herbrandSlope F) i := by
  rw [herbrandSlope]
  have h0 : (0 : ℝ) < Nat.card (F.lower 0) := by
    exact_mod_cast (show 0 < Nat.card (F.lower 0) from Finite.card_pos)
  apply (div_le_div_iff_of_pos_right h0).2
  exact_mod_cast (show 0 < Nat.card (F.lower (i + 1)) from Finite.card_pos)

theorem herbrandValueNat_nonneg (n : ℕ) :
    0 ≤ (herbrandValueNat F) n := by
  exact Finset.sum_nonneg fun i _ => (herbrandSlope_nonneg F) i

theorem nat_div_card_le_herbrandValueNat (n : ℕ) :
    (n : ℝ) / Nat.card (F.lower 0) ≤ (herbrandValueNat F) n := by
  rw [herbrandValueNat]
  calc
    (n : ℝ) / Nat.card (F.lower 0) =
        ∑ _i ∈ Finset.range n, (1 : ℝ) / Nat.card (F.lower 0) := by
          simp [div_eq_mul_inv]
    _ ≤ ∑ i ∈ Finset.range n, (herbrandSlope F) i := by
      exact Finset.sum_le_sum fun i _ => (one_div_card_le_herbrandSlope F) i

theorem herbrandValueNat_strictMono : StrictMono (herbrandValueNat F) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [(herbrandValueNat_succ F)]
  exact lt_add_of_pos_right _ ((herbrandSlope_pos F) n)

noncomputable def herbrandFunction (s : ℝ) : ℝ :=
  if 0 ≤ s then
    let m := ⌊s⌋₊
    (herbrandValueNat F) m +
      (s - (m : ℝ)) * (herbrandSlope F) m
  else
    s

omit [Finite G] in

theorem herbrandFunction_eq_of_card_lower_eq
    {G' : Type*} [Group G']
    (F' : AntitoneNormalSubgroupFiltration G')
    (hcard : ∀ n : ℕ, Nat.card (F.lower n) = Nat.card (F'.lower n))
    (s : ℝ) :
    (herbrandFunction F) s = (herbrandFunction F') s := by
  have hslope : ∀ n : ℕ,
      (herbrandSlope F) n = (herbrandSlope F') n := by
    intro n
    simp only [herbrandSlope, hcard]
  have hnat : ∀ n : ℕ,
      (herbrandValueNat F) n = (herbrandValueNat F') n := by
    intro n
    simp only [herbrandValueNat, hslope]
  by_cases hs : 0 ≤ s
  · simp only [herbrandFunction, hs, ↓reduceIte, hnat, hslope]
  · simp only [herbrandFunction, hs, ↓reduceIte]

omit [Finite G] in

theorem herbrandFunction_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    (herbrandFunction F) s = s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [herbrandFunction]
  · have hns : ¬ 0 ≤ s := not_le.mpr hs
    simp [herbrandFunction, hns]

omit [Finite G] in

@[simp] theorem herbrandFunction_zero : (herbrandFunction F) 0 = 0 := by
  simp [herbrandFunction]

omit [Finite G] in

@[simp] theorem herbrandFunction_neg_one : (herbrandFunction F) (-1) = -1 := by
  exact (herbrandFunction_of_nonpos F) (by norm_num)

omit [Finite G] in

theorem herbrandFunction_of_floor {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    (hm : ⌊s⌋₊ = m) :
    (herbrandFunction F) s = (herbrandValueNat F) m +
      (s - (m : ℝ)) * (herbrandSlope F) m := by
  simp [herbrandFunction, hs, hm]

omit [Finite G] in

@[simp] theorem herbrandFunction_nat (n : ℕ) :
    (herbrandFunction F) (n : ℝ) = (herbrandValueNat F) n := by
  simp [herbrandFunction]

theorem herbrandFunction_one_eq :
    (herbrandFunction F) 1 =
      (Nat.card (F.lower 1) : ℝ) / Nat.card (F.lower 0) := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    herbrandFunction_nat, show (1 : ℕ) = 0 + 1 by omega,
    herbrandValueNat_succ]
  simp [herbrandValueNat_zero, herbrandSlope]

theorem herbrandFunction_one_pos_le_one :
    0 < (herbrandFunction F) 1 ∧ (herbrandFunction F) 1 ≤ 1 := by
  have hden : (0 : ℝ) < Nat.card (F.lower 0) := by
    exact_mod_cast (show 0 < Nat.card (F.lower 0) from Finite.card_pos)
  have hnum : (0 : ℝ) < Nat.card (F.lower 1) := by
    exact_mod_cast (show 0 < Nat.card (F.lower 1) from Finite.card_pos)
  have hsub : F.lower 1 ≤ F.lower 0 := F.antitone (by omega)
  let incl : F.lower 1 → F.lower 0 := fun x => ⟨x.1, hsub x.2⟩
  have hincl : Function.Injective incl := by
    intro x y h
    have hval : (x : G) = (y : G) :=
      congrArg (fun z : F.lower 0 => (z : G)) h
    exact Subtype.ext hval
  have hcard : Nat.card (F.lower 1) ≤ Nat.card (F.lower 0) :=
    Nat.card_le_card_of_injective incl hincl
  rw [herbrandFunction_one_eq]
  constructor
  · exact div_pos hnum hden
  · apply (div_le_iff₀ hden).2
    simpa using (Nat.cast_le.mpr hcard :
      (Nat.card (F.lower 1) : ℝ) ≤ Nat.card (F.lower 0))

omit [Finite G] in

theorem herbrandFunction_eq_on_Ico (m : ℕ) {s : ℝ}
    (hms : (m : ℝ) ≤ s) (hsm : s < m + 1) :
    (herbrandFunction F) s = (herbrandValueNat F) m +
      (s - (m : ℝ)) * (herbrandSlope F) m := by
  apply (herbrandFunction_of_floor F) (le_trans (Nat.cast_nonneg m) hms) m
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hms)).2 ⟨hms, by simpa using hsm⟩

omit [Finite G] in

theorem herbrandFunction_eq_on_Icc (m : ℕ) {s : ℝ}
    (hms : (m : ℝ) ≤ s) (hsm : s ≤ m + 1) :
    (herbrandFunction F) s = (herbrandValueNat F) m +
      (s - (m : ℝ)) * (herbrandSlope F) m := by
  rcases hsm.eq_or_lt with hsm | hsm
  · subst s
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_num,
      (herbrandFunction_nat F), (herbrandValueNat_succ F)]
    norm_num
  · exact (herbrandFunction_eq_on_Ico F) m hms hsm

theorem herbrandFunction_eq_card_sum_of_mem_Icc (m : ℕ) {s : ℝ}
    (hms : (m : ℝ) ≤ s) (hsm : s ≤ m + 1) :
    (herbrandFunction F) s =
      ((∑ i ∈ Finset.range m, (Nat.card (F.lower (i + 1)) : ℝ)) +
          (s - m) * Nat.card (F.lower (m + 1))) /
        Nat.card (F.lower 0) := by
  rw [(herbrandFunction_eq_on_Icc F) m hms hsm]
  simp_rw [herbrandValueNat, herbrandSlope, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have h0 : (Nat.card (F.lower 0) : ℝ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (show 0 < Nat.card (F.lower 0) from Finite.card_pos))
  field_simp

theorem herbrandFunction_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (herbrandFunction F) s := by
  rw [(herbrandFunction_of_floor F) hs ⌊s⌋₊ rfl]
  exact add_nonneg ((herbrandValueNat_nonneg F) ⌊s⌋₊)
    (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hs))
      ((herbrandSlope_nonneg F) ⌊s⌋₊))

theorem herbrandFunction_strictMono : StrictMono (herbrandFunction F) := by
  intro s t hst
  by_cases ht : t ≤ 0
  · rw [(herbrandFunction_of_nonpos F) (le_trans hst.le ht),
      (herbrandFunction_of_nonpos F) ht]
    exact hst
  by_cases hs : s < 0
  · rw [(herbrandFunction_of_nonpos F) hs.le]
    exact lt_of_lt_of_le hs ((herbrandFunction_nonneg F) (le_of_not_ge ht))
  have hs0 : 0 ≤ s := le_of_not_gt hs
  have ht0 : 0 ≤ t := hs0.trans hst.le
  let m := ⌊s⌋₊
  let n := ⌊t⌋₊
  have hmle : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hmlt : s < m + 1 := by
    exact (Nat.floor_eq_iff hs0).1 rfl |>.2
  have hnle : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hnlt : t < n + 1 := by
    exact (Nat.floor_eq_iff ht0).1 rfl |>.2
  have hmn : m ≤ n := Nat.floor_mono hst.le
  rw [(herbrandFunction_eq_on_Ico F) m hmle hmlt,
    (herbrandFunction_eq_on_Ico F) n hnle hnlt]
  rcases hmn.eq_or_lt with hmn | hmn
  · rw [← hmn]
    nlinarith [(herbrandSlope_pos F) m]
  · have hs_upper :
        (herbrandValueNat F) m + (s - m) * (herbrandSlope F) m <
          (herbrandValueNat F) (m + 1) := by
      rw [(herbrandValueNat_succ F)]
      nlinarith [(herbrandSlope_pos F) m]
    have hnat : (herbrandValueNat F) (m + 1) ≤ (herbrandValueNat F) n := by
      exact (herbrandValueNat_strictMono F).monotone (by omega)
    have ht_lower : (herbrandValueNat F) n ≤
        (herbrandValueNat F) n + (t - n) * (herbrandSlope F) n := by
      exact le_add_of_nonneg_right
        (mul_nonneg (by exact sub_nonneg.mpr hnle)
          ((herbrandSlope_nonneg F) n))
    exact hs_upper.trans_le (hnat.trans ht_lower)

theorem herbrandFunction_surjective : Function.Surjective (herbrandFunction F) := by
  intro y
  by_cases hy : y ≤ 0
  · exact ⟨y, (herbrandFunction_of_nonpos F) hy⟩
  have hy0 : 0 < y := lt_of_not_ge hy
  let d : ℝ := Nat.card (F.lower 0)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (show 0 < Nat.card (F.lower 0) from Finite.card_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (y * d)
  have hyN : y ≤ (herbrandValueNat F) N := by
    apply le_trans ?_ ((nat_div_card_le_herbrandValueNat F) N)
    change y ≤ (N : ℝ) / d
    exact (le_div_iff₀ hd).2 hN.le
  let hex : ∃ n : ℕ, y ≤ (herbrandValueNat F) n := ⟨N, hyN⟩
  let n := Nat.find hex
  have hn_upper : y ≤ (herbrandValueNat F) n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [hn0, (herbrandValueNat_zero F)] at hn_upper
    exact hy hn_upper
  let m := n - 1
  have hn_eq : n = m + 1 := by
    dsimp [m]
    omega
  have hm_lt_n : m < n := by omega
  have hm_lower : (herbrandValueNat F) m < y := by
    exact lt_of_not_ge (Nat.find_min hex hm_lt_n)
  let x : ℝ := m +
    (y - (herbrandValueNat F) m) / (herbrandSlope F) m
  have hx_lower : (m : ℝ) ≤ x := by
    dsimp [x]
    exact le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hm_lower.le) ((herbrandSlope_nonneg F) m))
  have hx_upper : x ≤ m + 1 := by
    have hyadd : y ≤
        (herbrandValueNat F) m + (herbrandSlope F) m := by
      rw [← (herbrandValueNat_succ F), ← hn_eq]
      exact hn_upper
    have hfrac :
        (y - (herbrandValueNat F) m) / (herbrandSlope F) m ≤ 1 :=
      (div_le_one ((herbrandSlope_pos F) m)).2 (by linarith)
    dsimp [x]
    linarith
  refine ⟨x, ?_⟩
  rw [(herbrandFunction_eq_on_Icc F) m hx_lower hx_upper]
  dsimp [x]
  field_simp [((herbrandSlope_pos F) m).ne']
  ring

theorem continuous_herbrandFunction : Continuous (herbrandFunction F) :=
  (herbrandFunction_strictMono F).monotone.continuous_of_surjective
    (herbrandFunction_surjective F)

noncomputable def inverseHerbrandFunction (t : ℝ) : ℝ :=
  Function.invFun (herbrandFunction F) t

@[simp] theorem herbrandFunction_inverseHerbrandFunction (t : ℝ) :
    (herbrandFunction F) ((inverseHerbrandFunction F) t) = t :=
  Function.rightInverse_invFun (herbrandFunction_surjective F) t

@[simp] theorem inverseHerbrandFunction_herbrandFunction (s : ℝ) :
    (inverseHerbrandFunction F) ((herbrandFunction F) s) = s :=
  Function.leftInverse_invFun (herbrandFunction_strictMono F).injective s

theorem inverseHerbrandFunction_strictMono : StrictMono (inverseHerbrandFunction F) := by
  intro s t hst
  apply (herbrandFunction_strictMono F).lt_iff_lt.mp
  simpa using hst

theorem inverseHerbrandFunction_surjective : Function.Surjective (inverseHerbrandFunction F) := by
  intro s
  exact ⟨(herbrandFunction F) s, (inverseHerbrandFunction_herbrandFunction F) s⟩

theorem continuous_inverseHerbrandFunction : Continuous (inverseHerbrandFunction F) :=
  (inverseHerbrandFunction_strictMono F).monotone.continuous_of_surjective
    (inverseHerbrandFunction_surjective F)

noncomputable def herbrandOrderIso : ℝ ≃o ℝ where
  toFun := (herbrandFunction F)
  invFun := (inverseHerbrandFunction F)
  left_inv := (inverseHerbrandFunction_herbrandFunction F)
  right_inv := (herbrandFunction_inverseHerbrandFunction F)
  map_rel_iff' := (herbrandFunction_strictMono F).le_iff_le

theorem herbrandFunction_mem_Ici_neg_one_iff {s : ℝ} :
    (herbrandFunction F) s ∈ Set.Ici (-1) ↔ s ∈ Set.Ici (-1) := by
  change -1 ≤ (herbrandFunction F) s ↔ -1 ≤ s
  simpa only [(herbrandFunction_neg_one F)] using
    ((herbrandFunction_strictMono F).le_iff_le :
      (herbrandFunction F) (-1) ≤ (herbrandFunction F) s ↔ (-1 : ℝ) ≤ s)

theorem inverseHerbrandFunction_mem_Ici_neg_one_iff {t : ℝ} :
    (inverseHerbrandFunction F) t ∈ Set.Ici (-1) ↔ t ∈ Set.Ici (-1) := by
  change -1 ≤ (inverseHerbrandFunction F) t ↔ -1 ≤ t
  have hψ : (inverseHerbrandFunction F) (-1) = -1 := by
    simpa only [(herbrandFunction_neg_one F)] using
      (inverseHerbrandFunction_herbrandFunction F) (-1)
  simpa only [hψ] using
    ((inverseHerbrandFunction_strictMono F).le_iff_le :
      (inverseHerbrandFunction F) (-1) ≤ (inverseHerbrandFunction F) t ↔ (-1 : ℝ) ≤ t)

noncomputable def truncatedLowerDepth (n : ℕ) (σ : F.lower 0) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => (σ : G) ∈ F.lower (i + 1)).card

theorem card_lower_succ_eq_sum_indicator (i : ℕ) :
    Nat.card (F.lower (i + 1)) =
      ∑ σ : F.lower 0, if (σ : G) ∈ F.lower (i + 1) then 1 else 0 := by
  classical
  let ι : F.lower (i + 1) → F.lower 0 := fun σ =>
    ⟨(σ : G), F.antitone (Nat.zero_le (i + 1)) σ.property⟩
  have hι : Function.Injective ι := by
    intro σ τ h
    exact Subtype.ext (congrArg (fun x : F.lower 0 => (x : G)) h)
  rw [Nat.card_eq_fintype_card]
  change Finset.univ.card =
    ∑ σ : F.lower 0, if (σ : G) ∈ F.lower (i + 1) then 1 else 0
  rw [← Finset.card_image_of_injective Finset.univ hι]
  rw [show (∑ σ : F.lower 0,
      if (σ : G) ∈ F.lower (i + 1) then 1 else 0) =
      (Finset.univ.filter fun σ : F.lower 0 =>
        (σ : G) ∈ F.lower (i + 1)).card by simp]
  congr 1
  ext σ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨τ, hτ⟩
    have hcoe : (τ : G) = (σ : G) :=
      congrArg (fun z : F.lower 0 => (z : G)) hτ
    rw [← hcoe]
    exact τ.property
  · intro hσ
    refine ⟨⟨(σ : G), hσ⟩, ?_⟩
    exact Subtype.ext rfl

theorem herbrandValueNat_eq_depth_sum (n : ℕ) :
    (herbrandValueNat F) n =
      (∑ σ : F.lower 0, ((truncatedLowerDepth F) n σ : ℝ)) /
        Nat.card (F.lower 0) := by
  classical
  rw [herbrandValueNat]
  simp_rw [herbrandSlope, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [(card_lower_succ_eq_sum_indicator F)]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show (truncatedLowerDepth F) n σ =
      ∑ i ∈ Finset.range n, if (σ : G) ∈ F.lower (i + 1) then 1 else 0 by
    simp [truncatedLowerDepth]]
  push_cast
  rfl

theorem herbrandFunction_eq_depth_sum_of_mem_Icc (m : ℕ) {s : ℝ}
    (hms : (m : ℝ) ≤ s) (hsm : s ≤ m + 1) :
    (herbrandFunction F) s =
      ((∑ σ : F.lower 0, ((truncatedLowerDepth F) m σ : ℝ)) +
          (s - m) * Nat.card (F.lower (m + 1))) /
        Nat.card (F.lower 0) := by
  rw [(herbrandFunction_eq_on_Icc F) m hms hsm,
    (herbrandValueNat_eq_depth_sum F)]
  rw [herbrandSlope]
  have h0 : (Nat.card (F.lower 0) : ℝ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (show 0 < Nat.card (F.lower 0) from Finite.card_pos))
  field_simp

end AntitoneNormalSubgroupFiltration
end RamificationTheory.DiscreteValuationField
end
end


-- Catalan.Density.FinitePlacePreservation
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma preservesPrime_of_mem_finitePlaceDecompositionGroup
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (τ : L ≃ₐ[K] L)
    (hτ : τ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v) :
    PreservesPrime τ
      (finitePlaceExtensionCentre (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
  let instPlaceAction := finitePlaceMulAction K L
  let W := finitePlaceExtensionCentre (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)
  change τ ∈ HilbertRamification.absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) v).1 at hτ
  rw [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer v
    (chosenFinitePlaceExtension (L := L) v)] at hτ
  have hfix : finitePlaceEquiv K L τ W = W := MulAction.mem_stabilizer_iff.mp hτ
  have hmap : W.asIdeal.map (RingOfIntegers.mapAlgEquiv τ).toRingEquiv = W.asIdeal := by
    rw [← finitePlaceEquiv_asIdeal, hfix]
  intro x
  change (RingOfIntegers.mapAlgEquiv τ) x ∈ W.asIdeal ↔ x ∈ W.asIdeal
  calc
    (RingOfIntegers.mapAlgEquiv τ) x ∈ W.asIdeal ↔
        (RingOfIntegers.mapAlgEquiv τ) x ∈
          W.asIdeal.map (RingOfIntegers.mapAlgEquiv τ).toRingEquiv := by rw [hmap]
    _ ↔ x ∈ W.asIdeal := Ideal.apply_mem_of_equiv_iff

end Catalan.A3
end
end

