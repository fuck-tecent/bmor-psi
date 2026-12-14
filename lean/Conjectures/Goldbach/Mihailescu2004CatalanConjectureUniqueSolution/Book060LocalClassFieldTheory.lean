import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book055LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book056LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book057Cyclic
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.FixedFieldTower
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra Module

variable {A B K L : Type*}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Field L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

abbrev inertiaFieldOverDecompositionField
    (P : Ideal B) [MulSemiringAction G B] :
    IntermediateField (decompositionField (K := K) (L := L) G P) L :=
  IntermediateField.extendScalars
    (decompositionField_le_inertiaField (K := K) (L := L) G P)

variable {G}

@[simp]
theorem mem_inertiaFieldOverDecompositionField_iff
    {P : Ideal B} [MulSemiringAction G B] {x : L} :
    x ∈ inertiaFieldOverDecompositionField (K := K) (L := L) G P ↔
      ∀ σ ∈ inertiaGroup P G, σ • x = x := by
  rw [inertiaFieldOverDecompositionField, IntermediateField.mem_extendScalars,
    mem_inertiaField_iff]

variable (G)

@[simp]
theorem inertiaFieldOverDecompositionField_restrictScalars
    (P : Ideal B) [MulSemiringAction G B] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P).restrictScalars K =
      inertiaField (K := K) (L := L) G P :=
  rfl

def dedekindTower_decompositionGroupEquivGalDecompositionField
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionGroup P G ≃*
      (L ≃ₐ[decompositionField (K := K) (L := L) G P] L) :=
  haveI : Finite (decompositionGroup P G) := inferInstance
  IsGaloisGroup.mulEquivAlgEquiv
    (decompositionGroup P G)
    (decompositionField (K := K) (L := L) G P) L

@[simp]
theorem dedekindTower_decompositionGroupEquivGalDecompositionField_apply
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L]
    (σ : decompositionGroup P G) (x : L) :
    dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P σ x =
      (σ : G) • x :=
  rfl

theorem dedekindTower_decompositionField_finiteDimensional
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    FiniteDimensional (decompositionField (K := K) (L := L) G P) L := by
  have : Finite (decompositionGroup P G) := inferInstance
  exact
    IsGaloisGroup.finiteDimensional
      (decompositionGroup P G)
      (decompositionField (K := K) (L := L) G P) L

theorem dedekindTower_decompositionField_isGalois
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IsGalois (decompositionField (K := K) (L := L) G P) L := by
  have : Finite (decompositionGroup P G) := inferInstance
  exact
    IsGaloisGroup.isGalois
      (decompositionGroup P G)
      (decompositionField (K := K) (L := L) G P) L

abbrev inertiaGroupOverDecompositionField
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    Subgroup (L ≃ₐ[decompositionField (K := K) (L := L) G P] L) :=
  Subgroup.map
    (dedekindTower_decompositionGroupEquivGalDecompositionField
      (K := K) (L := L) G P).toMonoidHom
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G))

variable {G}

@[simp]
theorem mem_inertiaGroupOverDecompositionField_iff
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L]
    {σ : L ≃ₐ[decompositionField (K := K) (L := L) G P] L} :
    σ ∈ inertiaGroupOverDecompositionField (K := K) (L := L) G P ↔
      ∃ τ : (inertiaGroup P G).subgroupOf (decompositionGroup P G),
        dedekindTower_decompositionGroupEquivGalDecompositionField
          (K := K) (L := L) G P (τ : decompositionGroup P G) = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : decompositionGroup P G), τ.property, rfl⟩

variable (G)

instance inertiaGroupOverDecompositionField_normal
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    (inertiaGroupOverDecompositionField (K := K) (L := L) G P).Normal := by
  let e :=
    dedekindTower_decompositionGroupEquivGalDecompositionField
      (K := K) (L := L) G P
  simpa [inertiaGroupOverDecompositionField, e] using
    (Subgroup.Normal.map
      (inertiaSubgroupOfDecomposition_normal P G)
      e.toMonoidHom e.surjective)

theorem dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IntermediateField.fixedField
        (inertiaGroupOverDecompositionField (K := K) (L := L) G P) =
      inertiaFieldOverDecompositionField (K := K) (L := L) G P := by
  ext x
  rw [IntermediateField.mem_fixedField_iff,
    mem_inertiaFieldOverDecompositionField_iff]
  constructor
  · intro hx σ hσ
    let τ : decompositionGroup P G :=
      ⟨σ, Ideal.inertia_le_stabilizer (M := G) P hσ⟩
    have hτ :
        τ ∈ (inertiaGroup P G).subgroupOf (decompositionGroup P G) :=
      hσ
    have hτmap :
        dedekindTower_decompositionGroupEquivGalDecompositionField
            (K := K) (L := L) G P τ ∈
          inertiaGroupOverDecompositionField (K := K) (L := L) G P := by
      exact ⟨τ, hτ, rfl⟩
    simpa [τ] using hx
      (dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P τ) hτmap
  · intro hx σ hσ
    rcases
      (mem_inertiaGroupOverDecompositionField_iff
        (K := K) (L := L) (G := G) (P := P) (σ := σ)).mp hσ with
      ⟨τ, rfl⟩
    simpa using hx ((τ : decompositionGroup P G) : G) τ.property

theorem dedekindRamification_inertiaFieldOverDecompositionField_fixingSubgroup_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P).fixingSubgroup =
      inertiaGroupOverDecompositionField (K := K) (L := L) G P := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (K := K) (L := L) G P]
  exact
    IntermediateField.fixingSubgroup_fixedField
      (inertiaGroupOverDecompositionField (K := K) (L := L) G P)

instance inertiaFieldOverDecompositionField_isGalois
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IsGalois (decompositionField (K := K) (L := L) G P)
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  have := dedekindTower_decompositionField_isGalois (K := K) (L := L) G P
  rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (K := K) (L := L) G P]
  infer_instance

def dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionGroup P G ⧸
        (inertiaGroup P G).subgroupOf (decompositionGroup P G) ≃*
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
        decompositionField (K := K) (L := L) G P]
        inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
  haveI := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  haveI := dedekindTower_decompositionField_isGalois (K := K) (L := L) G P
  exact
    (QuotientGroup.congr
      ((inertiaGroup P G).subgroupOf (decompositionGroup P G))
      (inertiaGroupOverDecompositionField (K := K) (L := L) G P)
      (dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P)
      rfl).trans
      (by
        rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
          (K := K) (L := L) G P]
        exact
          IsGalois.normalAutEquivQuotient
            (inertiaGroupOverDecompositionField (K := K) (L := L) G P))

theorem dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_quotient_card
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
      Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  calc
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        Nat.card
          (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
            decompositionField (K := K) (L := L) G P]
            inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
      rw [← IsGalois.card_aut_eq_finrank]
    _ =
        Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) := by
      exact
        Nat.card_congr
          (dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
            (K := K) (L := L) G P).symm.toEquiv

def dedekindRamification_galInertiaFieldOverDecompositionEquivResidueGalois
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B] [SMulCommClass G A B]
    [Finite G] [IsGaloisGroup G K L] [Algebra.IsInvariant A B G] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
        decompositionField (K := K) (L := L) G P]
        inertiaFieldOverDecompositionField (K := K) (L := L) G P) ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  (dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
    (K := K) (L := L) G P).symm.trans
    (dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
      (A := A) (B := B) p P G)

theorem dedekindInertiaField_inertiaField_properties
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B] [SMulCommClass G A B]
    [Finite G] [IsGaloisGroup G K L] [Algebra.IsInvariant A B G] :
    IsGalois (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) ∧
      Nonempty
        ((inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
            decompositionField (K := K) (L := L) G P]
            inertiaFieldOverDecompositionField (K := K) (L := L) G P) ≃*
          (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) ∧
      fixingSubgroup G
          ((inertiaField (K := K) (L := L) G P : IntermediateField K L) :
            Set L) =
        inertiaGroup P G := by
  exact
    ⟨inferInstance,
      ⟨dedekindRamification_galInertiaFieldOverDecompositionEquivResidueGalois
        (A := A) (B := B) (K := K) (L := L) G p P⟩,
      dedekindRamification_inertiaField_fixingSubgroup_eq (K := K) (L := L) G P⟩

end Dedekind
end HilbertRamification
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.SUnit.GaloisAction
section
open scoped BigOperators Classical NumberField nonZeroDivisors
open IsDedekindDomain Module
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

noncomputable section

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def finitePlaceEquiv
    (σ : L ≃ₐ[K] L) :
    HeightOneSpectrum (𝓞 L) ≃
      HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.equivOfRingEquiv
    (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv

noncomputable def idealMapMulEquiv
    {R : Type*} [CommRing R]
    (e : R ≃+* R) : Ideal R ≃* Ideal R where
  toFun I := I.map e
  invFun I := I.map e.symm
  left_inv _ := Ideal.map_of_equiv e
  right_inv _ := Ideal.map_of_equiv e.symm
  map_mul' I J := Ideal.map_mul e I J

@[simp]
theorem idealMapMulEquiv_apply
    {R : Type*} [CommRing R]
    (e : R ≃+* R) (I : Ideal R) :
    idealMapMulEquiv e I = I.map e :=
  rfl

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_asIdeal
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    (finitePlaceEquiv K L σ v).asIdeal =
      v.asIdeal.map
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv := by
  ext x
  exact Ideal.symm_apply_mem_of_equiv_iff

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_one
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L (1 : L ≃ₐ[K] L) v = v := by
  apply HeightOneSpectrum.ext
  ext x
  change
    NumberField.RingOfIntegers.mapRingHom (1 : L ≃ₐ[K] L).symm.toRingHom x ∈
        v.asIdeal ↔
      x ∈ v.asIdeal
  have hx :
      NumberField.RingOfIntegers.mapRingHom (1 : L ≃ₐ[K] L).symm.toRingHom x =
        x := by
    apply NumberField.RingOfIntegers.ext
    rfl
  rw [hx]

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_mul
    (σ τ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L (σ * τ) v =
      finitePlaceEquiv K L σ
        (finitePlaceEquiv K L τ v) := by
  apply HeightOneSpectrum.ext
  ext x
  change
    NumberField.RingOfIntegers.mapRingHom (σ * τ).symm.toRingHom x ∈
        v.asIdeal ↔
      NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
          (NumberField.RingOfIntegers.mapRingHom σ.symm.toRingHom x) ∈
        v.asIdeal
  have hx :
      NumberField.RingOfIntegers.mapRingHom (σ * τ).symm.toRingHom x =
        NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
          (NumberField.RingOfIntegers.mapRingHom σ.symm.toRingHom x) := by
    apply NumberField.RingOfIntegers.ext
    rfl
  rw [hx]

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_inv_apply
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L σ
        (finitePlaceEquiv K L σ⁻¹ v) = v := by
  rw [← finitePlaceEquiv_mul]
  simp

noncomputable abbrev finitePlaceMulAction :
    MulAction (L ≃ₐ[K] L)
      (HeightOneSpectrum (𝓞 L)) where
  smul σ v := finitePlaceEquiv K L σ v
  one_smul := finitePlaceEquiv_one K L
  mul_smul := finitePlaceEquiv_mul K L

omit [NumberField K] in

theorem intValuation_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (r : 𝓞 L) :
    (finitePlaceEquiv K L σ v).intValuation
        (NumberField.RingOfIntegers.mapAlgEquiv σ r) =
      v.intValuation r := by
  let e := (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  by_cases hr : r = 0
  · subst r
    simp
  change
    (finitePlaceEquiv K L σ v).intValuation (e r) =
      v.intValuation r
  have her : e r ≠ 0 := by
    simpa using e.injective.ne hr
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity
      (finitePlaceEquiv K L σ v) her,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hr]
  congr 2
  have hspan :
      Ideal.span ({e r} : Set (𝓞 L)) =
        idealMapMulEquiv e (Ideal.span ({r} : Set (𝓞 L))) := by
    simp [idealMapMulEquiv, Ideal.map_span]
  rw [finitePlaceEquiv_asIdeal, hspan]
  norm_cast
  exact multiplicity_map_eq (idealMapMulEquiv e)
    (a := v.asIdeal) (b := Ideal.span ({r} : Set (𝓞 L)))

omit [NumberField K] in

theorem valuation_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (x : L) :
    (finitePlaceEquiv K L σ v).valuation L (σ x) =
      v.valuation L x := by
  obtain ⟨r, d, hrd⟩ :=
    IsLocalization.exists_mk'_eq (𝓞 L)⁰ x
  rw [← hrd, IsFractionRing.mk'_eq_div, map_div₀,
    map_div₀, map_div₀]
  have hσr :
      σ ((algebraMap (𝓞 L) L) r) =
        (algebraMap (𝓞 L) L)
          (NumberField.RingOfIntegers.mapAlgEquiv σ r) :=
    rfl
  have hσd :
      σ ((algebraMap (𝓞 L) L) (d : 𝓞 L)) =
        (algebraMap (𝓞 L) L)
          (NumberField.RingOfIntegers.mapAlgEquiv σ (d : 𝓞 L)) :=
    rfl
  rw [hσr, hσd]
  simp only [HeightOneSpectrum.valuation_of_algebraMap]
  rw [intValuation_finitePlaceEquiv, intValuation_finitePlaceEquiv]

theorem absNorm_map_ringEquiv
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Infinite R]
    (e : R ≃+* R) (I : Ideal R) :
    Ideal.absNorm (I.map e) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private theorem toNNReal_apply_congr
    {e f : NNReal} (he : e ≠ 0) (hf : f ≠ 0)
    (hef : e = f) (q : WithZero (Multiplicative ℤ)) :
    ((WithZeroMulInt.toNNReal he q : NNReal) : ℝ) =
      ((WithZeroMulInt.toNNReal hf q : NNReal) : ℝ) := by
  subst f
  rfl

omit [NumberField K] in

theorem adicAbv_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (x : L) :
    NumberField.HeightOneSpectrum.adicAbv L
        (finitePlaceEquiv K L σ v) (σ x) =
      NumberField.HeightOneSpectrum.adicAbv L v x := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def,
    valuation_finitePlaceEquiv]
  have hnorm :
      Ideal.absNorm (finitePlaceEquiv K L σ v).asIdeal =
        Ideal.absNorm v.asIdeal := by
    rw [finitePlaceEquiv_asIdeal, absNorm_map_ringEquiv]
  have hnorm_nnreal :
      (Ideal.absNorm
          (finitePlaceEquiv K L σ v).asIdeal : NNReal) =
        (Ideal.absNorm v.asIdeal : NNReal) := by
    exact_mod_cast hnorm
  exact toNNReal_apply_congr
    (NumberField.HeightOneSpectrum.absNorm_ne_zero
      (finitePlaceEquiv K L σ v))
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    hnorm_nnreal (v.valuation L x)

omit [NumberField K] [NumberField L] in

@[simp]
theorem infinitePlace_mult_smul
    (σ : L ≃ₐ[K] L)
    (w : NumberField.InfinitePlace L) :
    (σ • w).mult = w.mult := by
  unfold NumberField.InfinitePlace.mult
  rw [NumberField.InfinitePlace.isReal_smul_iff]

noncomputable abbrev fieldUnitsMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) Lˣ where
  smul σ x := Units.mapEquiv σ.toMulEquiv x
  one_smul x := by
    ext
    rfl
  mul_smul σ τ x := by
    ext
    rfl
  smul_one σ := map_one (Units.mapEquiv σ.toMulEquiv)
  smul_mul σ x y := map_mul (Units.mapEquiv σ.toMulEquiv) x y

section FinitePlaceAction

local instance :
    MulAction (L ≃ₐ[K] L)
      (HeightOneSpectrum (𝓞 L)) :=
  finitePlaceMulAction K L

local instance :
    MulDistribMulAction (L ≃ₐ[K] L) Lˣ :=
  fieldUnitsMulDistribMulAction K L

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlace_smul_def
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    σ • v = finitePlaceEquiv K L σ v :=
  rfl

def IsGaloisStableFinitePlaces
    (S : Finset (HeightOneSpectrum (𝓞 L))) : Prop :=
  ∀ (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)),
      v ∈ S ↔ σ • v ∈ S

omit [NumberField K] [NumberField L] in
theorem IsGaloisStableFinitePlaces.smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) {v : HeightOneSpectrum (𝓞 L)}
    (hv : v ∈ S) :
    σ • v ∈ S :=
  (hS σ v).mp hv

omit [NumberField K] [NumberField L] in
theorem IsGaloisStableFinitePlaces.smul_not_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) {v : HeightOneSpectrum (𝓞 L)}
    (hv : v ∉ S) :
    σ • v ∉ S := by
  intro hmem
  exact hv ((hS σ v).mpr hmem)

omit [NumberField K] in

theorem sUnit_smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) (x : Lˣ)
    (hx : x ∈ SUnitGroup (K := L) S) :
    σ • x ∈ SUnitGroup (K := L) S := by
  intro v hv
  let w : HeightOneSpectrum (𝓞 L) := σ⁻¹ • v
  have hw : w ∉ S := by
    intro hwmem
    exact hv ((hS σ⁻¹ v).mpr hwmem)
  have hxw : w.valuation L (x : L) = 1 :=
    hx w hw
  have htransport :=
    valuation_finitePlaceEquiv K L σ w (x : L)
  have hvw : finitePlaceEquiv K L σ w = v := by
    change
      finitePlaceEquiv K L σ
          (finitePlaceEquiv K L σ⁻¹ v) = v
    rw [← finitePlaceEquiv_mul]
    simp
  rw [hvw] at htransport
  change v.valuation L (σ (x : L)) = 1
  exact htransport.trans hxw

noncomputable abbrev sUnitMulDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup (K := L) S) :=
  stableSubgroupMulDistribMulAction
    (SUnitGroup (K := L) S)
    (sUnit_smul_mem K L hS)

omit [NumberField K] in
@[simp]
theorem sUnit_smul_coe
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : SUnitGroup (K := L) S) :
    letI := sUnitMulDistribMulAction K L S hS
    ((σ • x : SUnitGroup (K := L) S) : Lˣ) =
      Units.mapEquiv σ.toMulEquiv (x : Lˣ) :=
  rfl

noncomputable abbrev stableFinitePlaceMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulAction (L ≃ₐ[K] L) S where
  smul σ v :=
    ⟨σ • (v : HeightOneSpectrum (𝓞 L)),
      IsGaloisStableFinitePlaces.smul_mem K L hS σ
        v.property⟩
  one_smul v := by
    apply Subtype.ext
    exact one_smul _ (v : HeightOneSpectrum (𝓞 L))
  mul_smul σ τ v := by
    apply Subtype.ext
    exact mul_smul σ τ (v : HeightOneSpectrum (𝓞 L))

noncomputable abbrev logPlaceMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulAction (L ≃ₐ[K] L)
      (SUnitGroup.LogPlace (K := L) S) := by
  letI : MulAction (L ≃ₐ[K] L) S :=
    stableFinitePlaceMulAction K L S hS
  exact
    { smul := fun σ p =>
        match p with
        | Sum.inl w => Sum.inl (σ • w)
        | Sum.inr v => Sum.inr (σ • v)
      one_smul := by
        intro p
        cases p with
        | inl w =>
            change Sum.inl ((1 : L ≃ₐ[K] L) • w) =
              Sum.inl w
            rw [one_smul]
        | inr v =>
            change Sum.inr ((1 : L ≃ₐ[K] L) • v) =
              Sum.inr v
            rw [one_smul]
      mul_smul := by
        intro σ τ p
        cases p with
        | inl w =>
            change Sum.inl ((σ * τ) • w) =
              Sum.inl (σ • (τ • w))
            rw [mul_smul]
        | inr v =>
            change Sum.inr ((σ * τ) • v) =
              Sum.inr (σ • (τ • v))
            rw [mul_smul] }

noncomputable abbrev additiveSUnitDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (Additive (SUnitGroup (K := L) S)) := by
  letI := sUnitMulDistribMulAction K L S hS
  exact
    { smul := fun σ x =>
        Additive.ofMul
          (σ • (Additive.toMul x :
            SUnitGroup (K := L) S))
      one_smul := by
        intro x
        apply Additive.toMul.injective
        exact one_smul (L ≃ₐ[K] L) (Additive.toMul x :
          SUnitGroup (K := L) S)
      mul_smul := by
        intro σ τ x
        apply Additive.toMul.injective
        exact mul_smul σ τ (Additive.toMul x :
          SUnitGroup (K := L) S)
      smul_zero := by
        intro σ
        apply Additive.toMul.injective
        change σ • (1 : SUnitGroup (K := L) S) = 1
        exact MulDistribMulAction.smul_one σ
      smul_add := by
        intro σ x y
        apply Additive.toMul.injective
        exact MulDistribMulAction.smul_mul σ
          (Additive.toMul x : SUnitGroup (K := L) S)
          (Additive.toMul y : SUnitGroup (K := L) S) }

noncomputable abbrev fullLogSpaceDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.FullLogSpace (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  exact
    { smul := fun σ z p => z (σ⁻¹ • p)
      one_smul := by
        intro z
        funext p
        change z ((1 : L ≃ₐ[K] L)⁻¹ • p) = z p
        rw [inv_one, one_smul]
      mul_smul := by
        intro σ τ z
        funext p
        change z ((σ * τ)⁻¹ • p) =
          z (τ⁻¹ • (σ⁻¹ • p))
        rw [mul_inv_rev, mul_smul]
      smul_zero := by
        intro σ
        rfl
      smul_add := by
        intro σ z z'
        rfl }

omit [NumberField K] [NumberField L] in
@[simp]
theorem fullLogSpace_smul_apply
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S)
    (p : SUnitGroup.LogPlace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    (σ • z) p = z (σ⁻¹ • p) :=
  rfl

noncomputable def logPlacePermutationHom
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    (L ≃ₐ[K] L) →*
      Equiv.Perm (SUnitGroup.LogPlace (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  exact MulAction.toPermHom
    (L ≃ₐ[K] L) (SUnitGroup.LogPlace (K := L) S)

omit [NumberField K] [NumberField L] in
@[simp]
theorem logPlacePermutationHom_apply
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (p : SUnitGroup.LogPlace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    logPlacePermutationHom K L S hS σ p = σ • p :=
  rfl

omit [NumberField K] [NumberField L] in

theorem permutationRepresentation_logPlace
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    permutationRepresentation
        (logPlacePermutationHom K L S hS) σ z =
      σ • z := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  ext p
  rfl

omit [NumberField K] in

theorem coordinateSum_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    SUnitGroup.coordinateSum (K := L) S (σ • z) =
      SUnitGroup.coordinateSum (K := L) S z := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  change
    (∑ p : SUnitGroup.LogPlace (K := L) S,
      z (σ⁻¹ • p)) = ∑ p, z p
  exact
    Fintype.sum_equiv (MulAction.toPerm σ⁻¹)
      (fun p : SUnitGroup.LogPlace (K := L) S =>
        z (σ⁻¹ • p))
      z (fun _ => rfl)

noncomputable def normalizedLogDiagonal
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S :=
  fun _ =>
    (Fintype.card
      (SUnitGroup.LogPlace (K := L) S) : ℝ)⁻¹

@[simp]
theorem coordinateSum_normalizedLogDiagonal
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.coordinateSum (K := L) S
        (normalizedLogDiagonal L S) = 1 := by
  change
    (∑ _ : SUnitGroup.LogPlace (K := L) S,
      (Fintype.card
        (SUnitGroup.LogPlace (K := L) S) : ℝ)⁻¹) = 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀
    (by exact_mod_cast
      (Fintype.card_ne_zero :
        Fintype.card (SUnitGroup.LogPlace (K := L) S) ≠ 0))

noncomputable def fullLogSpaceSplit
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S →ₗ[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) where
  toFun z :=
    (⟨z -
        SUnitGroup.coordinateSum (K := L) S z •
          normalizedLogDiagonal L S, by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, map_smul,
        coordinateSum_normalizedLogDiagonal]
      simp⟩,
      SUnitGroup.coordinateSum (K := L) S z)
  map_add' z z' := by
    apply Prod.ext
    · ext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_add,
        Prod.fst_add, Submodule.coe_add]
      module
    · exact map_add
        (SUnitGroup.coordinateSum (K := L) S) z z'
  map_smul' c z := by
    apply Prod.ext
    · ext p
      simp only [Pi.smul_apply, Pi.sub_apply, map_smul,
        Prod.smul_fst, RingHom.id_apply, Submodule.coe_smul]
      module
    · exact map_smul
        (SUnitGroup.coordinateSum (K := L) S) c z

theorem fullLogSpaceSplit_injective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Injective (fullLogSpaceSplit L S) := by
  intro z z' h
  have hfirst :
      z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S =
        z' -
          SUnitGroup.coordinateSum (K := L) S z' •
            normalizedLogDiagonal L S :=
    congrArg
      (fun q =>
        ((q.1 :
          SUnitGroup.LogHyperplane (K := L) S) :
            SUnitGroup.FullLogSpace (K := L) S)) h
  have hsecond :
      SUnitGroup.coordinateSum (K := L) S z =
        SUnitGroup.coordinateSum (K := L) S z' :=
    congrArg Prod.snd h
  calc
    z =
        (z -
            SUnitGroup.coordinateSum (K := L) S z •
              normalizedLogDiagonal L S) +
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S := by
              symm
              exact sub_add_cancel _ _
    _ =
        (z' -
            SUnitGroup.coordinateSum (K := L) S z' •
              normalizedLogDiagonal L S) +
          SUnitGroup.coordinateSum (K := L) S z' •
            normalizedLogDiagonal L S := by
              rw [hfirst, hsecond]
    _ = z' := sub_add_cancel _ _

theorem fullLogSpaceSplit_surjective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Surjective (fullLogSpaceSplit L S) := by
  intro q
  let z : SUnitGroup.FullLogSpace (K := L) S :=
    (q.1 : SUnitGroup.FullLogSpace (K := L) S) +
      q.2 • normalizedLogDiagonal L S
  refine ⟨z, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change
      z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S =
        (q.1 : SUnitGroup.FullLogSpace (K := L) S)
    have hq :
        SUnitGroup.coordinateSum (K := L) S
            (q.1 : SUnitGroup.FullLogSpace (K := L) S) = 0 :=
      LinearMap.mem_ker.mp q.1.property
    simp [z, hq, coordinateSum_normalizedLogDiagonal]
  · change
      SUnitGroup.coordinateSum (K := L) S z = q.2
    have hq :
        SUnitGroup.coordinateSum (K := L) S
            (q.1 : SUnitGroup.FullLogSpace (K := L) S) = 0 :=
      LinearMap.mem_ker.mp q.1.property
    simp [z, hq, coordinateSum_normalizedLogDiagonal]

noncomputable def fullLogSpaceEquivHyperplaneProd
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S ≃ₗ[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  LinearEquiv.ofBijective
    (fullLogSpaceSplit L S)
    ⟨fullLogSpaceSplit_injective L S,
      fullLogSpaceSplit_surjective L S⟩

noncomputable def fullLogSpaceContinuousEquivHyperplaneProd
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S ≃L[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  (fullLogSpaceEquivHyperplaneProd L S).toContinuousLinearEquiv

noncomputable def fullLogLatticeRealBasis
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Basis
      (Module.Free.ChooseBasisIndex ℤ
        (SUnitGroup.fullLogLattice (K := L) S))
      ℝ (SUnitGroup.LogHyperplane (K := L) S) :=
  (Module.Free.chooseBasis ℤ
      (SUnitGroup.fullLogLattice (K := L) S)).ofZLatticeBasis
        ℝ (SUnitGroup.fullLogLattice (K := L) S)

noncomputable def fullLogHyperplaneDiagonalBasis
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Basis
      (Module.Free.ChooseBasisIndex ℤ
          (SUnitGroup.fullLogLattice (K := L) S) ⊕ Unit)
      ℝ (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  (fullLogLatticeRealBasis L S).prod (Basis.singleton Unit ℝ)

noncomputable def fullLogHyperplaneDiagonalLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Submodule ℤ
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  Submodule.span ℤ
    (Set.range (fullLogHyperplaneDiagonalBasis L S))

noncomputable def extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Submodule ℤ (SUnitGroup.FullLogSpace (K := L) S) :=
  ZLattice.comap ℝ
    (fullLogHyperplaneDiagonalLattice L S)
    (fullLogSpaceContinuousEquivHyperplaneProd L S).toLinearMap

instance instDiscreteTopology_extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    DiscreteTopology (extendedFullLogLattice L S) := by
  let : Module.Finite ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_finite ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let : Module.Free ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_free ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let :
      DiscreteTopology
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let e := fullLogSpaceContinuousEquivHyperplaneProd L S
  change
    DiscreteTopology
      (ZLattice.comap ℝ
        (fullLogHyperplaneDiagonalLattice L S)
        e.toLinearMap)
  exact
    ZLattice.comap_discreteTopology ℝ
      (fullLogHyperplaneDiagonalLattice L S)
      e.continuous e.injective

instance instIsZLattice_extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    IsZLattice ℝ (extendedFullLogLattice L S) := by
  let : Module.Finite ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_finite ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let : Module.Free ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_free ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let :
      DiscreteTopology
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let :
      IsZLattice ℝ
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let e := fullLogSpaceContinuousEquivHyperplaneProd L S
  change
    IsZLattice ℝ
      (ZLattice.comap ℝ
        (fullLogHyperplaneDiagonalLattice L S)
        e.toLinearMap)
  exact inferInstance

omit [NumberField K] in

theorem fullLogAmbient_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : Additive (SUnitGroup (K := L) S)) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    SUnitGroup.fullLogAmbient (K := L) S (σ • x) =
      σ • SUnitGroup.fullLogAmbient (K := L) S x := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let y : L :=
    (((Additive.toMul x :
      SUnitGroup (K := L) S) : Lˣ) : L)
  funext p
  cases p with
  | inl w =>
      change
        w.mult *
            Real.log (w (σ y)) =
          (σ⁻¹ • w).mult *
            Real.log ((σ⁻¹ • w) y)
      rw [infinitePlace_mult_smul]
      rfl
  | inr v =>
      change
        Real.log
            (NumberField.HeightOneSpectrum.adicAbv L
              (v : HeightOneSpectrum (𝓞 L))
              (σ y)) =
          Real.log
            (NumberField.HeightOneSpectrum.adicAbv L
              (finitePlaceEquiv K L σ⁻¹
                (v : HeightOneSpectrum (𝓞 L)))
              y)
      congr 1
      have h :=
        adicAbv_finitePlaceEquiv K L σ
          (finitePlaceEquiv K L σ⁻¹
            (v : HeightOneSpectrum (𝓞 L)))
          y
      simpa using h

noncomputable abbrev logHyperplaneDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.LogHyperplane (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  letI := fullLogSpaceDistribMulAction K L S hS
  exact
    { smul := fun σ z =>
        ⟨σ • (z :
            SUnitGroup.FullLogSpace (K := L) S), by
          apply LinearMap.mem_ker.mpr
          rw [coordinateSum_smul K L hS]
          exact LinearMap.mem_ker.mp z.property⟩
      one_smul := by
        intro z
        apply Subtype.ext
        exact one_smul (L ≃ₐ[K] L)
          (z : SUnitGroup.FullLogSpace (K := L) S)
      mul_smul := by
        intro σ τ z
        apply Subtype.ext
        exact mul_smul σ τ
          (z : SUnitGroup.FullLogSpace (K := L) S)
      smul_zero := by
        intro σ
        apply Subtype.ext
        exact DistribMulAction.smul_zero σ
      smul_add := by
        intro σ z z'
        apply Subtype.ext
        exact DistribMulAction.smul_add σ
          (z : SUnitGroup.FullLogSpace (K := L) S)
          (z' : SUnitGroup.FullLogSpace (K := L) S) }

omit [NumberField K] in

theorem fullLog_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : Additive (SUnitGroup (K := L) S)) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    SUnitGroup.fullLog (K := L) S (σ • x) =
      σ • SUnitGroup.fullLog (K := L) S x := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  apply Subtype.ext
  exact fullLogAmbient_smul K L hS σ x

theorem fullLog_ker_eq_torsion
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (SUnitGroup.fullLog (K := L) S).ker =
      AddCommGroup.torsion
        (Additive (SUnitGroup (K := L) S)) := by
  ext x
  change
    SUnitGroup.fullLog (K := L) S x = 0 ↔
      x ∈ AddCommGroup.torsion
        (Additive (SUnitGroup (K := L) S))
  exact SUnitGroup.fullLog_eq_zero_iff (K := L) S x

noncomputable def
    additiveSUnitQuotientTorsionEquivFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (Additive (SUnitGroup (K := L) S) ⧸
        AddCommGroup.torsion
          (Additive (SUnitGroup (K := L) S))) ≃+
      SUnitGroup.fullLogLattice (K := L) S := by
  let f :=
    SUnitGroup.fullLog (K := L) S
  have hker :
      f.ker =
        AddCommGroup.torsion
          (Additive (SUnitGroup (K := L) S)) :=
    fullLog_ker_eq_torsion L S
  have hrange :
      f.range =
        (SUnitGroup.fullLogLattice
          (K := L) S).toAddSubgroup := by
    rw [SUnitGroup.fullLogLattice_eq_range]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  exact
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      ((QuotientAddGroup.quotientKerEquivRange f).trans
        (AddEquiv.addSubgroupCongr hrange))

omit [NumberField K] in

theorem fullLogLattice_smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.LogHyperplane (K := L) S)
    (hz : z ∈ SUnitGroup.fullLogLattice (K := L) S) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    σ • z ∈ SUnitGroup.fullLogLattice (K := L) S := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  rw [SUnitGroup.fullLogLattice_eq_range] at hz ⊢
  obtain ⟨x, hx⟩ := hz
  change SUnitGroup.fullLog (K := L) S x = z at hx
  refine ⟨σ • x, ?_⟩
  change
    SUnitGroup.fullLog (K := L) S (σ • x) = σ • z
  rw [fullLog_smul K L hS, hx]

omit [NumberField K] in

theorem fullLogSpaceSplit_fst_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    (fullLogSpaceSplit L S (σ • z)).1 =
      σ • (fullLogSpaceSplit L S z).1 := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  apply Subtype.ext
  change
    σ • z -
        SUnitGroup.coordinateSum (K := L) S (σ • z) •
          normalizedLogDiagonal L S =
      σ •
        (z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S)
  rw [coordinateSum_smul K L hS]
  ext p
  rfl

omit [NumberField K] in

theorem fullLogSpaceSplit_snd_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    (fullLogSpaceSplit L S (σ • z)).2 =
      (fullLogSpaceSplit L S z).2 := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  exact coordinateSum_smul K L hS σ z

omit [NumberField K] in

theorem extendedFullLogLattice_permutation_stable
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    ∀ (σ : L ≃ₐ[K] L)
      (z : SUnitGroup.FullLogSpace (K := L) S),
      z ∈ extendedFullLogLattice L S →
        permutationRepresentation
            (logPlacePermutationHom K L S hS) σ z ∈
          extendedFullLogLattice L S := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  intro σ z hz
  rw [permutationRepresentation_logPlace K L hS]
  change
    fullLogSpaceSplit L S z ∈
      fullLogHyperplaneDiagonalLattice L S at hz
  change
    fullLogSpaceSplit L S (σ • z) ∈
      fullLogHyperplaneDiagonalLattice L S
  let b :=
    fullLogHyperplaneDiagonalBasis L S
  have hzrepr :
      ∀ i, b.repr (fullLogSpaceSplit L S z) i ∈
        Set.range (algebraMap ℤ ℝ) := by
    apply (b.mem_span_iff_repr_mem ℤ _).mp
    exact hz
  apply (b.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  cases i with
  | inl j =>
      have hzfirst :
          (fullLogSpaceSplit L S z).1 ∈
            SUnitGroup.fullLogLattice (K := L) S := by
        rw [←
          (Module.Free.chooseBasis ℤ
            (SUnitGroup.fullLogLattice
              (K := L) S)).ofZLatticeBasis_span ℝ]
        apply
          ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
            ℤ _).mpr
        intro k
        simpa only [b, fullLogHyperplaneDiagonalBasis,
          Basis.prod_repr_inl] using hzrepr (Sum.inl k)
      have hstable :=
        fullLogLattice_smul_mem K L hS σ
          (fullLogSpaceSplit L S z).1 hzfirst
      have hspanstable :
          σ • (fullLogSpaceSplit L S z).1 ∈
            Submodule.span ℤ
              (Set.range (fullLogLatticeRealBasis L S)) := by
        simpa only [fullLogLatticeRealBasis,
          (Module.Free.chooseBasis ℤ
            (SUnitGroup.fullLogLattice
              (K := L) S)).ofZLatticeBasis_span ℝ] using hstable
      have hcoord :=
        ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
          ℤ _).mp hspanstable j
      simpa only [b, fullLogHyperplaneDiagonalBasis,
        Basis.prod_repr_inl,
        fullLogSpaceSplit_fst_smul K L hS] using hcoord
  | inr j =>
      simpa only [b, fullLogHyperplaneDiagonalBasis,
        Basis.prod_repr_inr,
        fullLogSpaceSplit_snd_smul K L hS] using
        hzrepr (Sum.inr j)

theorem extendedFullLogPermutationSublattice_finite_quotient
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    Finite
      (extendedFullLogLattice L S ⧸
        (permutationSublattice
          (logPlacePermutationHom K L S hS)
          (extendedFullLogLattice L S)
          (extendedFullLogLattice_permutation_stable K L hS)).comap
            (extendedFullLogLattice L S).subtype) :=
  permutationSublattice_finite_quotient
    (logPlacePermutationHom K L S hS)
    (extendedFullLogLattice L S)
    (extendedFullLogLattice_permutation_stable K L hS)

theorem
    extendedFullLogLattice_herbrandQuotient_eq_stabilizerProduct
    (K L : Type) [Field K] [NumberField K]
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
    letI _ambientAction :
        DistribMulAction (L ≃ₐ[K] L)
          (extendedFullLogLattice L S) :=
      completePermutationLatticeDistribMulAction
        ρ (extendedFullLogLattice L S)
        (extendedFullLogLattice_permutation_stable
          K L hS)
    letI _ambientMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S)) :=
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
            (extendedFullLogLattice L S)) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S))
          _ _ _ _ σ h.1 h.2 =
        ∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ) := by
  let ρ :=
    logPlacePermutationHom K L S hS
  exact
    completePermutationLattice_herbrandQuotient_eq_stabilizerProduct
      (G := L ≃ₐ[K] L)
      (ι := SUnitGroup.LogPlace (K := L) S)
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS) σ hgen

end FinitePlaceAction
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.ChangedUniformizer
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

def standardLubinTateChangedUniformizer
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (u : F.valuationSubringˣ) :
    F.valuationSubring :=
  (u : F.valuationSubring) * π

theorem standardLubinTateChangedUniformizer_eq_unit_mul
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (u : F.valuationSubringˣ) :
    standardLubinTateChangedUniformizer F π u =
      (u : F.valuationSubring) * π :=
  rfl

theorem standardLubinTateChangedUniformizer_isUniformizer
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) :
    F.toCompleteDVF.valuation.IsUniformizer
      (standardLubinTateChangedUniformizer F π u : K) := by
  exact hπ.of_associated
    (associated_unit_mul_right π (u : F.valuationSubring) u.isUnit)

abbrev standardLubinTateChangedLevelField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :=
  standardLubinTateLevelField
    (standardLubinTateChangedUniformizer_isUniformizer hπ u) n

noncomputable abbrev standardLubinTateChangedLevelGenerator
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField hπ u n :=
  standardLubinTateLevelGenerator
    (standardLubinTateChangedUniformizer_isUniformizer hπ u) n

def standardLubinTateChangedNormSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Subgroup Kˣ :=
  standardLubinTateNormSubgroup
    (standardLubinTateChangedUniformizer_isUniformizer hπ u) n

noncomputable def standardLubinTateUnitFactorFieldUnit
    (F : LocalField.{u, v} K) (u : F.valuationSubringˣ) :
    Kˣ :=
  CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF u

@[simp]
theorem standardLubinTateUnitFactorFieldUnit_coe
    (F : LocalField.{u, v} K) (u : F.valuationSubringˣ) :
    (standardLubinTateUnitFactorFieldUnit F u : K) =
      (u : F.valuationSubring) := by
  exact CompleteDVF.coe_valuationSubringUnitsToFieldUnits_apply
    F.toCompleteDVF u

noncomputable def standardLubinTateChangedUniformizerUnit
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) :
    Kˣ :=
  standardLubinTateBaseUniformizerUnit
    (standardLubinTateChangedUniformizer_isUniformizer hπ u)

@[simp]
theorem standardLubinTateChangedUniformizerUnit_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) :
    (standardLubinTateChangedUniformizerUnit hπ u : K) =
      (standardLubinTateChangedUniformizer F π u : K) := by
  exact standardLubinTateBaseUniformizerUnit_coe
    (standardLubinTateChangedUniformizer_isUniformizer hπ u)

theorem standardLubinTateChangedUniformizerUnit_eq_unit_mul
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) :
    standardLubinTateChangedUniformizerUnit hπ u =
      standardLubinTateUnitFactorFieldUnit F u *
        standardLubinTateBaseUniformizerUnit hπ := by
  apply Units.ext
  simp [standardLubinTateChangedUniformizer]

theorem standardLubinTateUnitFactorFieldUnit_eq_changed_mul_uniformizer_inv
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) :
    standardLubinTateUnitFactorFieldUnit F u =
      standardLubinTateChangedUniformizerUnit hπ u *
        (standardLubinTateBaseUniformizerUnit hπ)⁻¹ := by
  rw [standardLubinTateChangedUniformizerUnit_eq_unit_mul]
  simp

theorem standardLubinTateChanged_norm_neg_levelGenerator
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra.norm K
        (-standardLubinTateChangedLevelGenerator hπ u n) =
      (standardLubinTateChangedUniformizer F π u : K) :=
  standardLubinTate_norm_neg_levelGenerator
    (standardLubinTateChangedUniformizer_isUniformizer hπ u) n

theorem standardLubinTateChangedUniformizerUnit_mem_changedNormSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedUniformizerUnit hπ u ∈
      standardLubinTateChangedNormSubgroup hπ u n := by
  exact standardLubinTateBaseUniformizerUnit_mem_normSubgroup
    (standardLubinTateChangedUniformizer_isUniformizer hπ u) n

theorem
    standardLubinTateChangedUniformizerUnit_mem_standardNormSubgroup_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedUniformizerUnit hπ u ∈
        standardLubinTateNormSubgroup hπ n ↔
      standardLubinTateUnitFactorFieldUnit F u ∈
        standardLubinTateNormSubgroup hπ n := by
  let N := standardLubinTateNormSubgroup hπ n
  let ϖ := standardLubinTateBaseUniformizerUnit hπ
  have hϖ : ϖ ∈ N :=
    standardLubinTateBaseUniformizerUnit_mem_normSubgroup hπ n
  have hϖinv : ϖ⁻¹ ∈ N :=
    standardLubinTateBaseUniformizerUnit_inv_mem_normSubgroup hπ n
  constructor
  · intro hchanged
    rw [standardLubinTateChangedUniformizerUnit_eq_unit_mul] at hchanged
    have hcancel := N.mul_mem hchanged hϖinv
    change standardLubinTateUnitFactorFieldUnit F u ∈ N
    simpa [ϖ, mul_assoc] using hcancel
  · intro hu
    rw [standardLubinTateChangedUniformizerUnit_eq_unit_mul]
    change standardLubinTateUnitFactorFieldUnit F u * ϖ ∈ N
    exact N.mul_mem hu hϖ

theorem
    standardLubinTateChangedUniformizerUnit_inv_mem_standardNormSubgroup_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedUniformizerUnit hπ u)⁻¹ ∈
        standardLubinTateNormSubgroup hπ n ↔
      standardLubinTateUnitFactorFieldUnit F u ∈
        standardLubinTateNormSubgroup hπ n := by
  let N := standardLubinTateNormSubgroup hπ n
  constructor
  · intro hinv
    apply
      (standardLubinTateChangedUniformizerUnit_mem_standardNormSubgroup_iff
        hπ u n).1
    simpa using N.inv_mem hinv
  · intro hu
    exact N.inv_mem
      ((standardLubinTateChangedUniformizerUnit_mem_standardNormSubgroup_iff
        hπ u n).2 hu)

theorem
    standardLubinTateUnitFactorFieldUnit_mem_standardNormSubgroup_of_algEquiv
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (e : standardLubinTateChangedLevelField hπ u n ≃ₐ[K]
      standardLubinTateLevelField hπ n) :
    standardLubinTateUnitFactorFieldUnit F u ∈
      standardLubinTateNormSubgroup hπ n := by
  have hchanged :
      standardLubinTateChangedUniformizerUnit hπ u ∈
        standardLubinTateChangedNormSubgroup hπ u n :=
    standardLubinTateChangedUniformizerUnit_mem_changedNormSubgroup
      hπ u n
  have htransport :
      standardLubinTateChangedUniformizerUnit hπ u ∈
        standardLubinTateNormSubgroup hπ n := by
    change standardLubinTateChangedUniformizerUnit hπ u ∈
      LocalFieldTheory.localNormSubgroup K
        (standardLubinTateChangedLevelField hπ u n) at hchanged
    rcases hchanged with ⟨y, hy⟩
    change standardLubinTateChangedUniformizerUnit hπ u ∈
      LocalFieldTheory.localNormSubgroup K
        (standardLubinTateLevelField hπ n)
    refine ⟨Units.mapEquiv e.toMulEquiv y, ?_⟩
    calc
      LocalFieldTheory.normUnits K
          (standardLubinTateLevelField hπ n)
          (Units.mapEquiv e.toMulEquiv y) =
          LocalFieldTheory.normUnits K
            (standardLubinTateChangedLevelField hπ u n) y := by
        apply Units.ext
        exact Algebra.norm_eq_of_algEquiv e
          y.val
      _ = standardLubinTateChangedUniformizerUnit hπ u := hy
  exact
    (standardLubinTateChangedUniformizerUnit_mem_standardNormSubgroup_iff
      hπ u n).1 htransport

end LubinTate

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.PrimeContractions
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra NumberField
open scoped Pointwise

noncomputable local instance instancePrimeContractions1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


variable {K L : Type*}
variable [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

theorem ringOfIntegers_moduleFinite :
    Module.Finite (𝓞 K) (𝓞 L) := by
  exact
    ⟨(isNoetherian_def.mp
      (inferInstance : IsNoetherian (𝓞 K) (𝓞 L)) ⊤)⟩

theorem ringOfIntegers_under_ne_bot
    {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
    [Algebra E F] (P : Ideal (𝓞 F)) [P.IsMaximal] :
    P.under (𝓞 E) ≠ ⊥ := by
  exact
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P.under (𝓞 E)) inferInstance
      (RingOfIntegers.not_isField E)

abbrev basePrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 K) :=
  P.under (𝓞 K)

instance basePrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (basePrime (K := K) P).IsPrime :=
  inferInstance

instance basePrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (basePrime (K := K) P) := ⟨rfl⟩

theorem basePrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    basePrime (K := K) P ≠ ⊥ := by
  exact ringOfIntegers_under_ne_bot (E := K) (F := L) P

abbrev decompositionFieldPrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 (decompositionField (K := K) (L := L) G P)) :=
  P.under (𝓞 (decompositionField (K := K) (L := L) G P))

instance decompositionFieldPrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (decompositionFieldPrime (K := K) (L := L) G P).IsPrime :=
  inferInstance

instance decompositionFieldPrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (decompositionFieldPrime (K := K) (L := L) G P) := ⟨rfl⟩

instance decompositionFieldPrime_liesOver_basePrime
    (P : Ideal (𝓞 L)) :
    (decompositionFieldPrime (K := K) (L := L) G P).LiesOver
      (basePrime (K := K) P) :=
  Ideal.LiesOver.tower_bot P
    (decompositionFieldPrime (K := K) (L := L) G P)
    (basePrime (K := K) P)

theorem decompositionFieldPrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    decompositionFieldPrime (K := K) (L := L) G P ≠ ⊥ := by
  exact
    ringOfIntegers_under_ne_bot
      (E := decompositionField (K := K) (L := L) G P) (F := L) P

abbrev inertiaFieldPrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 (inertiaField (K := K) (L := L) G P)) :=
  P.under (𝓞 (inertiaField (K := K) (L := L) G P))

instance inertiaFieldPrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (inertiaFieldPrime (K := K) (L := L) G P).IsPrime :=
  inferInstance

instance inertiaFieldPrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (inertiaFieldPrime (K := K) (L := L) G P) := ⟨rfl⟩

instance inertiaField_algebra_decompositionField
    (P : Ideal (𝓞 L)) :
    Algebra (decompositionField (K := K) (L := L) G P)
      (inertiaField (K := K) (L := L) G P) := by
  change
    Algebra (decompositionField (K := K) (L := L) G P)
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P)
  infer_instance

instance ringOfIntegers_isScalarTower_decomposition_inertia
    (P : Ideal (𝓞 L)) :
    IsScalarTower
      (𝓞 (decompositionField (K := K) (L := L) G P))
      (𝓞 (inertiaField (K := K) (L := L) G P))
      (𝓞 L) := by
  change
    IsScalarTower
      (𝓞 (decompositionField (K := K) (L := L) G P))
      (𝓞 (inertiaFieldOverDecompositionField (K := K) (L := L) G P))
      (𝓞 L)
  infer_instance

instance inertiaFieldPrime_liesOver_decompositionFieldPrime
    (P : Ideal (𝓞 L)) :
    (inertiaFieldPrime (K := K) (L := L) G P).LiesOver
      (decompositionFieldPrime (K := K) (L := L) G P) :=
  Ideal.LiesOver.tower_bot P
    (inertiaFieldPrime (K := K) (L := L) G P)
    (decompositionFieldPrime (K := K) (L := L) G P)

instance inertiaFieldPrime_liesOver_basePrime
    (P : Ideal (𝓞 L)) :
    (inertiaFieldPrime (K := K) (L := L) G P).LiesOver
      (basePrime (K := K) P) :=
  Ideal.LiesOver.tower_bot P
    (inertiaFieldPrime (K := K) (L := L) G P)
    (basePrime (K := K) P)

theorem inertiaFieldPrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    inertiaFieldPrime (K := K) (L := L) G P ≠ ⊥ := by
  exact
    ringOfIntegers_under_ne_bot
      (E := inertiaField (K := K) (L := L) G P) (F := L) P

end Dedekind
end HilbertRamification
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.PrincipalUnits.Trace
section
noncomputable section

universe u

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open Filter

namespace UnramifiedPrincipalUnits

theorem quotientNorm_oneAdd_uniformizerPow_eq_trace
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (r : 𝒪[L]) :
    let πL := integerRingMapOfValuationExtension K L (chosenIntegerRingUniformizer K)
    let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
    let a : (𝓂[L] ^ n : Ideal 𝒪[L]) :=
      maximalIdealPowMulUniformizerPowMap L πL hπL n r
    Additive.ofMul
        (principalUnitsSuccQuotMapOfUnramifiedValuation K L n
          (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n
            (principalUnitsSuccQuotMk L n
              (principalUnitOneAddOfMemPowSubgroup L hn (a : 𝒪[L]) a.2)))) =
      (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn).symm
        (algebraMap 𝓀[K] 𝓀[L]
          (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))) := by
  classical
  intro πL hπL a
  let b : (𝓂[L] ^ n : Ideal 𝒪[L]) :=
    ⟨Finset.univ.sum fun σ : Gal(L / K) =>
        galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (a : 𝒪[L]),
      by
        exact Ideal.sum_mem _ fun σ _ =>
          (integerRingEquiv_mem_maximalIdeal_pow L
            (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) n
            (a : 𝒪[L])).2 a.2⟩
  have hnorm :=
    principalUnitsSuccQuotMap_normOfUnramifiedValuationOfIsIntegralClosure_oneAdd_base_eq_sum
      K L n hn a
  change Additive.ofMul
      (principalUnitsSuccQuotMapOfUnramifiedValuation K L n
        (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n
          (principalUnitsSuccQuotMk L n
            (principalUnitOneAddOfMemPowSubgroup L hn (a : 𝒪[L]) a.2)))) =
    (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn).symm
      (algebraMap 𝓀[K] 𝓀[L]
        (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r)))
  rw [hnorm]
  rw [principalUnitsSuccQuotAddEquivResidueOfIrreducible_symm_apply]
  change Additive.ofMul (principalUnitsSuccQuotOfIdealPow L n hn b) =
    principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd L n hn
      (residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L πL hπL n
        (algebraMap 𝓀[K] 𝓀[L]
          (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))))
  rw [← principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_mk L n hn b]
  change principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd L n hn
      (maximalIdealPowSuccQuotMk L n b) =
    principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd L n hn
      (residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L πL hπL n
        (algebraMap 𝓀[K] 𝓀[L]
          (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))))
  congr 1
  have hb_eq :
      (b : 𝒪[L]) =
        (Finset.univ.sum fun σ : Gal(L / K) =>
          galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r) * πL ^ n := by
    simpa [b, a, πL] using
      galoisGroup_sum_mul_base_uniformizer_pow_eq_coeff_sum_of_isIntegralClosure K L n r
  rw [show maximalIdealPowSuccQuotMk L n b =
      maximalIdealPowSuccQuotMulUniformizerPowMap L πL hπL n
        (Finset.univ.sum fun σ : Gal(L / K) =>
          galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r) by
    rw [maximalIdealPowSuccQuotMulUniformizerPowMap_apply]
    apply congrArg (maximalIdealPowSuccQuotMk L n)
    apply Subtype.ext
    calc
      (b : 𝒪[L]) = (Finset.univ.sum fun σ : Gal(L / K) =>
            galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r) * πL ^ n := hb_eq
      _ =
          ((maximalIdealPowMulUniformizerPowMap L πL hπL n
            (Finset.univ.sum fun σ : Gal(L / K) =>
              galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r) :
            (𝓂[L] ^ n : Ideal 𝒪[L])) : 𝒪[L]) := by
        rw [maximalIdealPowMulUniformizerPowMap_apply]]
  exact
    galoisSum_uniformizerGraded_eq_residueTrace
      K L n r

end UnramifiedPrincipalUnits

theorem principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_oneAdd_uniformizer_pow_eq_trace
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (r : 𝒪[L]) :
    let πK := chosenIntegerRingUniformizer K
    let πL := integerRingMapOfValuationExtension K L πK
    let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
    let a : (𝓂[L] ^ n : Ideal 𝒪[L]) :=
      maximalIdealPowMulUniformizerPowMap L πL hπL n r
    Additive.ofMul
        (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n
          (principalUnitsSuccQuotMk L n
            (principalUnitOneAddOfMemPowSubgroup L hn (a : 𝒪[L]) a.2))) =
      (principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
        (chosenIntegerRingUniformizer_irreducible K) n hn).symm
        (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r)) := by
  classical
  intro πK πL hπL a
  let x :=
    principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n
      (principalUnitsSuccQuotMk L n
        (principalUnitOneAddOfMemPowSubgroup L hn (a : 𝒪[L]) a.2))
  let y :=
    (principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
      (chosenIntegerRingUniformizer_irreducible K) n hn).symm
      (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))
  have hxmap :
      MonoidHom.toAdditive (principalUnitsSuccQuotMapOfUnramifiedValuation K L n)
          (Additive.ofMul x) =
        (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn).symm
          (algebraMap 𝓀[K] 𝓀[L]
            (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))) := by
    simpa [x, πK, πL, hπL, a] using
    UnramifiedPrincipalUnits.quotientNorm_oneAdd_uniformizerPow_eq_trace
        K L n hn r
  have hymap :
      MonoidHom.toAdditive (principalUnitsSuccQuotMapOfUnramifiedValuation K L n) y =
        (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn).symm
          (algebraMap 𝓀[K] 𝓀[L]
            (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))) := by
    simpa [y, πK, πL, hπL, residueFieldMapOfValuationExtension_eq_algebraMap] using
      principalUnitsSuccQuotAddEquivResidueOfIrreducible_symm_map K L n hn
        (Algebra.trace 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[L] r))
  have hmul : x = Additive.toMul y := by
    apply principalUnitsSuccQuotMapOfUnramifiedValuation_injective K L n hn
    apply Additive.ofMul.injective
    change MonoidHom.toAdditive (principalUnitsSuccQuotMapOfUnramifiedValuation K L n)
        (Additive.ofMul x) =
      MonoidHom.toAdditive (principalUnitsSuccQuotMapOfUnramifiedValuation K L n) y
    exact hxmap.trans hymap.symm
  change Additive.ofMul x = y
  simpa using congrArg Additive.ofMul hmul

theorem principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_trace_coord
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (x : 𝓀[L]) :
    let πK := chosenIntegerRingUniformizer K
    let πL := integerRingMapOfValuationExtension K L πK
    let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
    let eK := principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
      (chosenIntegerRingUniformizer_irreducible K) n hn
    let eL := principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn
    MonoidHom.toAdditive
        (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n)
        (eL.symm x) =
      eK.symm (Algebra.trace 𝓀[K] 𝓀[L] x) := by
  classical
  intro πK πL hπL eK eL
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  have hrep :=
    principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_oneAdd_uniformizer_pow_eq_trace
      K L n hn r
  rw [principalUnitsSuccQuotAddEquivResidueOfIrreducible_symm_residue]
  change Additive.ofMul _ = _
  simpa only [eK, eL, πK, πL, hπL, toMul_ofMul] using hrep

noncomputable def principalUnitsSuccQuotTraceOfUnramifiedValuation (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    Additive (PrincipalUnitsSuccQuot L n) →+ Additive (PrincipalUnitsSuccQuot K n) :=
  let πK := chosenIntegerRingUniformizer K
  let πL := integerRingMapOfValuationExtension K L πK
  let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
  ((principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
    (chosenIntegerRingUniformizer_irreducible K) n hn).symm.toAddMonoidHom).comp
    ((Algebra.trace 𝓀[K] 𝓀[L]).toAddMonoidHom.comp
      (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn).toAddMonoidHom)

@[simp]
theorem principalUnitsSuccQuotTraceOfUnramifiedValuation_apply
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (x : Additive (PrincipalUnitsSuccQuot L n)) :
    let πK := chosenIntegerRingUniformizer K
    let πL := integerRingMapOfValuationExtension K L πK
    let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
    principalUnitsSuccQuotTraceOfUnramifiedValuation K L n hn x =
      (principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
        (chosenIntegerRingUniformizer_irreducible K) n hn).symm
        (Algebra.trace 𝓀[K] 𝓀[L]
          (principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn x)) :=
  rfl

theorem principalUnitsSuccQuotTraceOfUnramifiedValuation_surjective
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective (principalUnitsSuccQuotTraceOfUnramifiedValuation K L n hn) := by
  classical
  intro y
  let πK := chosenIntegerRingUniformizer K
  let πL := integerRingMapOfValuationExtension K L πK
  let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
  let eK := principalUnitsSuccQuotAddEquivResidueOfIrreducible K πK
    (chosenIntegerRingUniformizer_irreducible K) n hn
  let eL := principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn
  obtain ⟨x, hx⟩ :=
    residueField_trace_surjective_of_valuationExtension K L (eK y)
  refine ⟨eL.symm x, ?_⟩
  change
    (((eK.symm.toAddMonoidHom).comp
      ((Algebra.trace 𝓀[K] 𝓀[L]).toAddMonoidHom.comp eL.toAddMonoidHom))
      (eL.symm x)) = y
  simp [hx]

theorem principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_eq_trace
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    MonoidHom.toAdditive
        (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n) =
      principalUnitsSuccQuotTraceOfUnramifiedValuation K L n hn := by
  apply AddMonoidHom.ext
  intro x
  let πK := chosenIntegerRingUniformizer K
  let πL := integerRingMapOfValuationExtension K L πK
  let hπL := integerRingMap_uniformizer_irreducible_of_unramifiedValuation K L
  let eL := principalUnitsSuccQuotAddEquivResidueOfIrreducible L πL hπL n hn
  have hcoord :=
    principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_trace_coord
      K L n hn (eL x)
  simpa [principalUnitsSuccQuotTraceOfUnramifiedValuation, πK, πL, hπL, eL]
    using hcoord

theorem principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_toAdditive_surjective
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective
      (MonoidHom.toAdditive
        (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n)) := by
  rw [principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_eq_trace
    K L n hn]
  exact principalUnitsSuccQuotTraceOfUnramifiedValuation_surjective K L n hn

theorem principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_surjective
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective
      (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n) := by
  intro y
  obtain ⟨x, hx⟩ :=
    principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_toAdditive_surjective
      K L n hn (Additive.ofMul y)
  refine ⟨Additive.toMul x, ?_⟩
  apply Additive.ofMul.injective
  change MonoidHom.toAdditive
      (principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure K L n)
      (Additive.ofMul (Additive.toMul x)) = Additive.ofMul y
  simpa using hx

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.RootCharacters
section
namespace KummerTheory

open groupCohomology

section RootQuotientPrelim

variable {L : Type*} [Field L]

theorem div_pow_eq_one_of_pow_eq_pow
    {n : ℕ} {u v : Lˣ} (h : u ^ n = v ^ n) :
    (u / v) ^ n = 1 := by
  rw [div_pow, h]
  exact div_self' (v ^ n)

end RootQuotientPrelim

section TorsionSubgroups

variable (L : Type*) [Field L]

def nthRootsSubgroup (n : ℕ) : Subgroup Lˣ where
  carrier := {u | u ^ n = 1}
  one_mem' := by
    simp
  mul_mem' := by
    intro u v hu hv
    change (u * v) ^ n = 1
    rw [mul_pow, hu, hv, one_mul]
  inv_mem' := by
    intro u hu
    change u⁻¹ ^ n = 1
    rw [inv_pow, hu, inv_one]

@[simp] theorem mem_nthRootsSubgroup_iff {n : ℕ} {u : Lˣ} :
    u ∈ nthRootsSubgroup L n ↔ u ^ n = 1 :=
  Iff.rfl

theorem div_mem_nthRootsSubgroup_of_pow_eq_pow
    {n : ℕ} {u v : Lˣ} (h : u ^ n = v ^ n) :
    u / v ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff]
  exact div_pow_eq_one_of_pow_eq_pow (n := n) h

theorem smul_mem_nthRootsSubgroup
    {K : Type*} [Field K] [Algebra K L]
    (n : ℕ) (σ : Gal(L/K)) {u : Lˣ}
    (hu : u ∈ nthRootsSubgroup L n) :
    σ • u ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff] at hu ⊢
  calc
    (σ • u) ^ n = σ • (u ^ n) := by
      exact (map_pow (MulDistribMulAction.toMonoidHom Lˣ σ) u n).symm
    _ = 1 := by simp [hu]

end TorsionSubgroups

section RootQuotients

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def rootQuotient (β : Lˣ) (σ : Gal(L/K)) : Lˣ :=
  σ • β / β

@[simp] theorem rootQuotient_one (β : Lˣ) :
    rootQuotient (K := K) (L := L) β 1 = 1 := by
  simp [rootQuotient]

@[simp] theorem rootQuotient_mul_right (β : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ * β = σ • β := by
  simp [rootQuotient]

@[simp] theorem rootQuotient_algebraMap_unit (u : Kˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (Units.map (algebraMap K L).toMonoidHom u) σ = 1 := by
  unfold rootQuotient
  ext
  simp

theorem rootQuotient_mul_root (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (u * v) σ =
      rootQuotient (K := K) (L := L) u σ *
        rootQuotient (K := K) (L := L) v σ := by
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem rootQuotient_eq_one_iff (β : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ = 1 ↔ σ • β = β := by
  unfold rootQuotient
  exact div_eq_one

theorem rootQuotient_mul (β : Lˣ) (σ τ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β (σ * τ) =
      σ • rootQuotient (K := K) (L := L) β τ *
        rootQuotient (K := K) (L := L) β σ := by
  rw [rootQuotient]
  rw [mul_smul]
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem isMulCocycle₁_rootQuotient (β : Lˣ) :
    IsMulCocycle₁ (rootQuotient (K := K) (L := L) β) := by
  intro σ τ
  exact rootQuotient_mul (K := K) (L := L) β σ τ

theorem rootQuotient_inv (β : Lˣ) (σ : Gal(L/K)) :
    σ • rootQuotient (K := K) (L := L) β σ⁻¹ =
      (rootQuotient (K := K) (L := L) β σ)⁻¹ := by
  exact groupCohomology.map_inv_of_isMulCocycle₁
    (isMulCocycle₁_rootQuotient (K := K) (L := L) β) σ

theorem rootQuotient_div (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (u / v) σ =
      rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ := by
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem rootQuotient_changeRoot (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ =
      rootQuotient (K := K) (L := L) (u / v) σ := by
  exact (rootQuotient_div (K := K) (L := L) u v σ).symm

theorem rootQuotient_pow_eq_one_of_pow_fixed
    {n : ℕ} {β : Lˣ} (hβ : ∀ σ : Gal(L/K), σ • (β ^ n) = β ^ n)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ ^ n = 1 := by
  unfold rootQuotient
  apply div_pow_eq_one_of_pow_eq_pow
  exact (map_pow (MulDistribMulAction.toMonoidHom Lˣ σ) β n).symm.trans (hβ σ)

theorem rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
    {n : ℕ} {β : Lˣ} (hβ : ∀ σ : Gal(L/K), σ • (β ^ n) = β ^ n)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff]
  exact rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L) hβ σ

end RootQuotients

section RadicalData

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

structure RadicalDatum (n : ℕ+) where

  carrier : Subgroup Kˣ

  root : carrier → Lˣ

  root_pow_eq : ∀ a : carrier,
    root a ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1

namespace RadicalDatum

variable {n : ℕ+} (D : RadicalDatum (K := K) (L := L) n)

@[simp] theorem root_pow_eq_map (a : D.carrier) :
    D.root a ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1 :=
  D.root_pow_eq a

theorem div_pow_eq_one_of_same_image
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1) :
    (u / v) ^ (n : ℕ) = 1 := by
  exact div_pow_eq_one_of_pow_eq_pow (n := (n : ℕ)) (hu.trans hv.symm)

def rootCocycle (a : D.carrier) (σ : Gal(L/K)) : Lˣ :=
  rootQuotient (K := K) (L := L) (D.root a) σ

@[simp] theorem rootCocycle_one (a : D.carrier) :
    D.rootCocycle a 1 = 1 := by
  simp [rootCocycle]

theorem rootCocycle_mul (a : D.carrier) (σ τ : Gal(L/K)) :
    D.rootCocycle a (σ * τ) =
      σ • D.rootCocycle a τ * D.rootCocycle a σ := by
  exact rootQuotient_mul (K := K) (L := L) (D.root a) σ τ

theorem isMulCocycle₁_rootCocycle (a : D.carrier) :
    IsMulCocycle₁ (D.rootCocycle a) := by
  exact isMulCocycle₁_rootQuotient (K := K) (L := L) (D.root a)

@[simp] theorem smul_algebraMap_unit (σ : Gal(L/K)) (u : Kˣ) :
    σ • Units.map (algebraMap K L).toMonoidHom u =
      Units.map (algebraMap K L).toMonoidHom u := by
  ext
  simp

theorem rootCocycle_pow_eq_one (a : D.carrier) (σ : Gal(L/K)) :
    D.rootCocycle a σ ^ (n : ℕ) = 1 := by
  refine rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L)
      (β := D.root a) ?_ σ
  intro τ
  rw [D.root_pow_eq_map]
  exact smul_algebraMap_unit (K := K) (L := L) τ a.1

theorem rootCocycle_mem_nthRootsSubgroup (a : D.carrier) (σ : Gal(L/K)) :
    D.rootCocycle a σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.rootCocycle_pow_eq_one a σ

theorem changeRoot_rootQuotient_pow_eq_one
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    (rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ) ^ (n : ℕ) = 1 := by
  rw [rootQuotient_changeRoot]
  refine rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L)
      (β := u / v) ?_ σ
  intro τ
  have hpow : (u / v) ^ (n : ℕ) = 1 :=
    D.div_pow_eq_one_of_same_image a hu hv
  rw [hpow]
  simp

theorem changeRoot_rootQuotient_mem_nthRootsSubgroup
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.changeRoot_rootQuotient_pow_eq_one a hu hv σ

theorem rootQuotient_eq_rootCocycle_of_same_pow
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {u : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ = D.rootCocycle a σ := by
  have hpow : (u / D.root a) ^ (n : ℕ) = 1 := by
    exact D.div_pow_eq_one_of_same_image a hu (D.root_pow_eq_map a)
  have hfixed_delta : σ • (u / D.root a) = u / D.root a :=
    hfixed σ (u / D.root a) hpow
  have hquot_one : rootQuotient (K := K) (L := L) (u / D.root a) σ = 1 :=
    (rootQuotient_eq_one_iff (K := K) (L := L) (u / D.root a) σ).2 hfixed_delta
  have hdiv_one : rootQuotient (K := K) (L := L) u σ / D.rootCocycle a σ = 1 := by
    rw [rootCocycle, rootQuotient_changeRoot]
    exact hquot_one
  exact div_eq_one.mp hdiv_one

def rootCharacter (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Gal(L/K) →* Lˣ where
  toFun := D.rootCocycle a
  map_one' := by
    exact D.rootCocycle_one a
  map_mul' := by
    intro σ τ
    rw [D.rootCocycle_mul]
    rw [hfixed σ (D.rootCocycle a τ) (D.rootCocycle_pow_eq_one a τ)]
    exact mul_comm _ _

@[simp] theorem rootCharacter_apply (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ = D.rootCocycle a σ :=
  rfl

theorem rootCharacter_eq_of_same_pow
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {u : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ = D.rootCharacter a hfixed σ := by
  rw [D.rootCharacter_apply]
  exact D.rootQuotient_eq_rootCocycle_of_same_pow hfixed a hu σ

theorem rootCharacter_pow_eq_one (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ ^ (n : ℕ) = 1 := by
  rw [D.rootCharacter_apply]
  exact D.rootCocycle_pow_eq_one a σ

theorem rootCharacter_mem_nthRootsSubgroup (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.rootCharacter_pow_eq_one a hfixed σ

end RadicalDatum
end RadicalData

end KummerTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.PrincipalUnits.Lift
section
noncomputable section

universe u

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open Filter

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_lift_mod_succ
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    ∃ x : principalUnits L n,
      principalUnitsSuccQuotMk K n
          (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n x) =
        principalUnitsSuccQuotMk K n y := by
  obtain ⟨q, hq⟩ :=
    principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_surjective
      K L n hn (principalUnitsSuccQuotMk K n y)
  obtain ⟨x, rfl⟩ := principalUnitsSuccQuotMk_surjective L n q
  refine ⟨x, ?_⟩
  simpa [principalUnitsSuccQuotNormOfUnramifiedValuationOfIsIntegralClosure_mk]
    using hq

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_div_lift_mem_succ
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    ∃ x : principalUnits L n,
      y / principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n x ∈
        (principalUnits K (n + 1)).subgroupOf (principalUnits K n) := by
  obtain ⟨x, hx⟩ :=
    principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_lift_mod_succ K L n hn y
  refine ⟨x, ?_⟩
  exact (principalUnitsSuccQuotMk_eq_iff_div_mem K n y
    (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n x)).1 hx.symm

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_approx_mem_add
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n d : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    ∃ x : principalUnits L n,
      ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
        principalUnits K (n + d) := by
  induction d with
  | zero =>
      refine ⟨1, ?_⟩
      change (y : 𝒪[K]ˣ) / normIntegerUnits K L (1 : 𝒪[L]ˣ) ∈
        principalUnits K (n + 0)
      rw [(normIntegerUnits K L).map_one, div_one, Nat.add_zero]
      exact y.2
  | succ d ih =>
      obtain ⟨x, hx⟩ := ih
      let r : principalUnits K (n + d) :=
        ⟨(y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ), hx⟩
      have hnd : 1 ≤ n + d := le_trans hn (Nat.le_add_right n d)
      obtain ⟨z, hz⟩ :=
        principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_div_lift_mem_succ
          K L (n + d) hnd r
      let x' : principalUnits L n :=
        ⟨(x : 𝒪[L]ˣ) * (z : 𝒪[L]ˣ),
          (principalUnits L n).mul_mem x.2
            (principalUnits_antitone L (Nat.le_add_right n d) z.2)⟩
      refine ⟨x', ?_⟩
      have hzUnit :
          (((r / principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
              (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ) ∈
            principalUnits K ((n + d) + 1)) := hz
      have hresEq :
          (y : 𝒪[K]ˣ) / normIntegerUnits K L ((x' : principalUnits L n) :
              𝒪[L]ˣ) =
            ((r / principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
                (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ) := by
        change
          (y : 𝒪[K]ˣ) / normIntegerUnits K L ((x' : principalUnits L n) :
              𝒪[L]ˣ) =
            (r : 𝒪[K]ˣ) /
              ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
                  (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ)
        simp only [x', r, principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_apply,
          (normIntegerUnits K L).map_mul]
        simp [div_eq_mul_inv, mul_assoc, mul_comm]
      rw [hresEq]
      simpa [Nat.add_assoc] using hzUnit

noncomputable def chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrection
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat)
    (s : {x : principalUnits L n //
        ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
          principalUnits K (n + d)}) :
    principalUnits L (n + d) :=
  let r : principalUnits K (n + d) :=
    ⟨(y : 𝒪[K]ˣ) / normIntegerUnits K L (s.1 : 𝒪[L]ˣ), s.2⟩
  have hnd : 1 ≤ n + d := le_trans hn (Nat.le_add_right n d)
  Classical.choose
    (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_div_lift_mem_succ
      K L (n + d) hnd r)

noncomputable def principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat)
    (s : {x : principalUnits L n //
        ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
          principalUnits K (n + d)}) :
    {x : principalUnits L n //
      ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
        principalUnits K (n + (d + 1))} := by
  let r : principalUnits K (n + d) :=
    ⟨(y : 𝒪[K]ˣ) / normIntegerUnits K L (s.1 : 𝒪[L]ˣ), s.2⟩
  let z : principalUnits L (n + d) :=
    chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrection
      K L n hn y d s
  let x' : principalUnits L n :=
    ⟨(s.1 : 𝒪[L]ˣ) * (z : 𝒪[L]ˣ),
      (principalUnits L n).mul_mem s.1.2
        (principalUnits_antitone L (Nat.le_add_right n d) z.2)⟩
  have hz :
      (((r / principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
          (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ) ∈
        principalUnits K ((n + d) + 1)) :=
    by
      have hnd : 1 ≤ n + d := le_trans hn (Nat.le_add_right n d)
      dsimp [z, chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrection]
      exact Classical.choose_spec
        (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_div_lift_mem_succ
          K L (n + d) hnd r)
  refine ⟨x', ?_⟩
  have hresEq :
      (y : 𝒪[K]ˣ) / normIntegerUnits K L (x' : 𝒪[L]ˣ) =
        ((r / principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
            (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ) := by
    change
      (y : 𝒪[K]ˣ) / normIntegerUnits K L (x' : 𝒪[L]ˣ) =
        (r : 𝒪[K]ˣ) /
          ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L
              (n + d) z : principalUnits K (n + d)) : 𝒪[K]ˣ)
    simp only [x', r, principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_apply,
      (normIntegerUnits K L).map_mul]
    exact div_mul_eq_div_div _ _ _
  rw [hresEq]
  simpa [Nat.add_assoc] using hz

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep_div_mem
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat)
    (s : {x : principalUnits L n //
        ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
          principalUnits K (n + d)}) :
    (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep
          K L n hn y d s).1 : 𝒪[L]ˣ) /
        (s.1 : 𝒪[L]ˣ)) ∈ principalUnits L (n + d) := by
  let z : principalUnits L (n + d) :=
    chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrection
      K L n hn y d s
  change (((s.1 : 𝒪[L]ˣ) * (z : 𝒪[L]ˣ)) / (s.1 : 𝒪[L]ˣ)) ∈
    principalUnits L (n + d)
  rw [mul_div_cancel_left]
  exact z.2

noncomputable def principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    (d : Nat) →
      {x : principalUnits L n //
        ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
          principalUnits K (n + d)}
  | 0 => by
      refine ⟨1, ?_⟩
      change (y : 𝒪[K]ˣ) / normIntegerUnits K L (1 : 𝒪[L]ˣ) ∈
        principalUnits K (n + 0)
      rw [(normIntegerUnits K L).map_one, div_one, Nat.add_zero]
      exact y.2
  | d + 1 =>
      principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep K L n hn y d
        (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d)

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_succ_div_mem
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat) :
    ((((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y (d + 1)).1 : principalUnits L n) : 𝒪[L]ˣ) /
        (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ)) ∈
      principalUnits L (n + d) := by
  change
    (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep K L n hn y d
          (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
            K L n hn y d)).1 : 𝒪[L]ˣ) /
        ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : 𝒪[L]ˣ)) ∈ principalUnits L (n + d)
  exact principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxStep_div_mem
    K L n hn y d
    (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
      K L n hn y d)

noncomputable def chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrectionSeq
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    ∀ d : Nat, principalUnits L (n + d) :=
  fun d =>
    ⟨(((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y (d + 1)).1 : principalUnits L n) : 𝒪[L]ˣ) /
        (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ),
      principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_succ_div_mem
        K L n hn y d⟩

theorem principalUnitsCorrectionProduct_approxCorrectionSeqOfIsIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat) :
    principalUnitsCorrectionProduct L n
        (chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrectionSeq
          K L n hn y) d =
      (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ) := by
  induction d with
  | zero =>
      simp [principalUnitsCorrectionProduct_zero,
        principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState]
  | succ d ih =>
      rw [principalUnitsCorrectionProduct_succ, ih]
      change
        (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
            K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ) *
            ((((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
              K L n hn y (d + 1)).1 : principalUnits L n) : 𝒪[L]ˣ) /
              (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
                K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ)) =
          (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
            K L n hn y (d + 1)).1 : principalUnits L n) : 𝒪[L]ˣ)
      rw [mul_comm, div_mul_cancel]

theorem exists_tendsto_principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) :
    ∃ x : principalUnits L n, Filter.Tendsto
      (fun d : Nat =>
        ((((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ) : 𝒪[L]))
      Filter.atTop (nhds (((x : principalUnits L n) : 𝒪[L]ˣ) : 𝒪[L])) := by
  obtain ⟨x, hx⟩ :=
    exists_tendsto_principalUnitsCorrectionProduct_principalUnit L n hn
      (chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrectionSeq
        K L n hn y)
  refine ⟨x, ?_⟩
  have hseq :
      (fun d : Nat =>
        ((principalUnitsCorrectionProduct L n
            (chosenPrincipalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxCorrectionSeq
              K L n hn y) d : 𝒪[L]ˣ) : 𝒪[L])) =
        (fun d : Nat =>
          ((((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
            K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ) : 𝒪[L])) := by
    funext d
    rw [principalUnitsCorrectionProduct_approxCorrectionSeqOfIsIntegralClosure
      K L n hn y d]
  simpa [hseq] using hx

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_error_mem
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n) (d : Nat) :
    ((y : 𝒪[K]ˣ) /
        normIntegerUnits K L
          ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
            K L n hn y d).1 : 𝒪[L]ˣ)) ∈
      principalUnits K (n + d) :=
  (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
    K L n hn y d).2

theorem eventually_normIntegerUnits_div_mem_principalUnits_of_tendsto_units_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    {f : Nat → 𝒪[L]ˣ} {x : 𝒪[L]ˣ} (n : Nat)
    (hf : Tendsto (fun d : Nat => ((f d : 𝒪[L]ˣ) : 𝒪[L])) atTop
      (nhds ((x : 𝒪[L]ˣ) : 𝒪[L]))) :
    ∀ᶠ d in atTop,
      normIntegerUnits K L (f d) / normIntegerUnits K L x ∈ principalUnits K n := by
  have hdiv := eventually_div_mem_principalUnits_of_tendsto_units L n hf
  filter_upwards [hdiv] with d hd
  have hnorm : normIntegerUnits K L (f d / x) ∈ principalUnits K n :=
    normIntegerUnits_mem_principalUnits_of_unramifiedValuation_of_isIntegralClosure
      K L n (f d / x) hd
  simpa [(normIntegerUnits K L).map_div] using hnorm

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_limit_error_mem_add_all
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (y : principalUnits K n)
    (x : principalUnits L n)
    (hx : Tendsto
      (fun d : Nat =>
        ((((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
          K L n hn y d).1 : principalUnits L n) : 𝒪[L]ˣ) : 𝒪[L]))
      atTop (nhds (((x : principalUnits L n) : 𝒪[L]ˣ) : 𝒪[L]))) :
    ∀ d : Nat,
      ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
        principalUnits K (n + d) := by
  intro d
  let f : Nat → 𝒪[L]ˣ := fun i =>
    (((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
      K L n hn y i).1 : principalUnits L n) : 𝒪[L]ˣ)
  have hnormEv : ∀ᶠ i in atTop,
      normIntegerUnits K L (f i) / normIntegerUnits K L (x : 𝒪[L]ˣ) ∈
        principalUnits K (n + d) := by
    exact
      eventually_normIntegerUnits_div_mem_principalUnits_of_tendsto_units_of_isIntegralClosure
        K L (n + d) hx
  have hge : ∀ᶠ i : Nat in atTop, d ≤ i := eventually_ge_atTop d
  rcases (hnormEv.and hge).exists with ⟨i, hboth⟩
  rcases hboth with ⟨hnorm, hdi⟩
  have herrDeep :
      ((y : 𝒪[K]ˣ) /
          normIntegerUnits K L
            ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
              K L n hn y i).1 : 𝒪[L]ˣ)) ∈
        principalUnits K (n + i) :=
    principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_error_mem
      K L n hn y i
  have herr :
      ((y : 𝒪[K]ˣ) /
          normIntegerUnits K L
            ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
              K L n hn y i).1 : 𝒪[L]ˣ)) ∈
        principalUnits K (n + d) :=
    principalUnits_antitone K (Nat.add_le_add_left hdi n) herrDeep
  have heq :
      (y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ) =
        ((y : 𝒪[K]ˣ) /
          normIntegerUnits K L
            ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
              K L n hn y i).1 : 𝒪[L]ˣ)) *
        (normIntegerUnits K L
            ((principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
              K L n hn y i).1 : 𝒪[L]ˣ) /
          normIntegerUnits K L (x : 𝒪[L]ˣ)) := by
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  rw [heq]
  exact (principalUnits K (n + d)).mul_mem herr (by simpa [f] using hnorm)

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_eq_of_error_mem_add_all
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (y : principalUnits K n) (x : principalUnits L n)
    (h : ∀ d : Nat,
      ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) ∈
        principalUnits K (n + d)) :
    (y : 𝒪[K]ˣ) = normIntegerUnits K L (x : 𝒪[L]ˣ) := by
  have hOne :
      (y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ) = 1 :=
    principalUnits_eq_one_of_mem_add_all K n
      ((y : 𝒪[K]ˣ) / normIntegerUnits K L (x : 𝒪[L]ˣ)) h
  exact div_eq_one.mp hOne

theorem principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_surjective
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) :
    Function.Surjective (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n) := by
  intro y
  obtain ⟨x, hx⟩ :=
    exists_tendsto_principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState
      K L n hn y
  refine ⟨x, ?_⟩
  have hmem :=
    principalUnitsNormOfUnramifiedValuationOfIsIntegralClosureApproxState_limit_error_mem_add_all
      K L n hn y x hx
  have hEq :
      (y : 𝒪[K]ˣ) = normIntegerUnits K L (x : 𝒪[L]ˣ) :=
    principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_eq_of_error_mem_add_all
      K L n y x hmem
  apply Subtype.ext
  simpa [principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_apply] using hEq.symm

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.RadicalQuotient
section
namespace KummerTheory

section RadicalQuotient

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace RadicalDatum

variable {n : ℕ+} (D : RadicalDatum (K := K) (L := L) n)

theorem rootCharacter_mul_withoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (a b : D.carrier) :
    D.rootCharacter (a * b) hfixed =
      D.rootCharacter a hfixed * D.rootCharacter b hfixed := by
  apply MonoidHom.ext
  intro σ
  change D.rootCocycle (a * b) σ = D.rootCocycle a σ * D.rootCocycle b σ
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed (a * b) (u := D.root a * D.root b)]
  · exact rootQuotient_mul_root (K := K) (L := L) (D.root a) (D.root b) σ
  · rw [mul_pow, D.root_pow_eq_map, D.root_pow_eq_map]
    exact (map_mul (Units.map (algebraMap K L).toMonoidHom) a.1 b.1).symm

theorem rootCharacter_one_withoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.rootCharacter 1 hfixed = 1 := by
  apply MonoidHom.ext
  intro σ
  rw [D.rootCharacter_apply]
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed (1 : D.carrier)
    (u := Units.map (algebraMap K L).toMonoidHom (1 : Kˣ))]
  · exact rootQuotient_algebraMap_unit (K := K) (L := L) 1 σ
  · simp

def rootCharacterToMuWithoutSection (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Gal(L/K) →* nthRootsSubgroup L (n : ℕ) where
  toFun := fun σ =>
    ⟨D.rootCharacter a hfixed σ, D.rootCharacter_mem_nthRootsSubgroup a hfixed σ⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (D.rootCharacter a hfixed)
  map_mul' := by
    intro σ τ
    apply Subtype.ext
    exact map_mul (D.rootCharacter a hfixed) σ τ

@[simp] theorem rootCharacterToMuWithoutSection_apply (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacterToMuWithoutSection a hfixed σ =
      ⟨D.rootCharacter a hfixed σ, D.rootCharacter_mem_nthRootsSubgroup a hfixed σ⟩ :=
  rfl

def kummerCharacterWithoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.carrier →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) where
  toFun := fun a => D.rootCharacterToMuWithoutSection a hfixed
  map_one' := by
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
      (D.rootCharacter_one_withoutSection hfixed)
  map_mul' := by
    intro a b
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
      (D.rootCharacter_mul_withoutSection hfixed a b)

def ambientNthPowersSubgroup : Subgroup D.carrier :=
  (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range.comap D.carrier.subtype

theorem mem_ambientNthPowersSubgroup_iff {a : D.carrier} :
    a ∈ D.ambientNthPowersSubgroup ↔ ∃ b : Kˣ, b ^ (n : ℕ) = a.1 :=
  Iff.rfl

theorem rootCharacter_eq_one_of_mem_ambientNthPowers
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {a : D.carrier} (ha : a ∈ D.ambientNthPowersSubgroup) :
    D.rootCharacter a hfixed = 1 := by
  obtain ⟨b, hb⟩ := (D.mem_ambientNthPowersSubgroup_iff).1 ha
  apply MonoidHom.ext
  intro σ
  rw [D.rootCharacter_apply]
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed a
    (u := Units.map (algebraMap K L).toMonoidHom b)]
  · exact rootQuotient_algebraMap_unit (K := K) (L := L) b σ
  · rw [← map_pow, hb]

theorem ambientNthPowersSubgroup_le_ker
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.ambientNthPowersSubgroup ≤ MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
  intro a ha
  change D.kummerCharacterWithoutSection hfixed a = 1
  apply MonoidHom.ext
  intro σ
  apply Subtype.ext
  exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
    (D.rootCharacter_eq_one_of_mem_ambientNthPowers hfixed ha)

theorem ker_kummerCharacterWithoutSection_eq_ambientNthPowers
    [IsGalois K L]
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) =
      D.ambientNthPowersSubgroup := by
  apply le_antisymm
  · intro a ha
    have hroot : ∀ σ : Gal(L/K), σ • D.root a = D.root a := by
      intro σ
      have hvalue : D.rootCharacterToMuWithoutSection a hfixed σ = 1 := by
        have happ := congrArg
          (fun χ : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) ↦ χ σ) ha
        simpa [kummerCharacterWithoutSection] using happ
      have hquot : rootQuotient (K := K) (L := L) (D.root a) σ = 1 := by
        exact congrArg Subtype.val hvalue
      exact (rootQuotient_eq_one_iff (K := K) (L := L) (D.root a) σ).1 hquot
    have hfixedVal : ∀ σ : Gal(L/K), σ (D.root a : L) = D.root a := by
      intro σ
      exact congrArg Units.val (hroot σ)
    obtain ⟨b, hb⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L) (D.root a : L)).2
        hfixedVal
    have hb0 : b ≠ 0 := by
      intro hbzero
      have : (D.root a : L) = 0 := by simpa [hbzero] using hb.symm
      exact Units.ne_zero (D.root a) this
    refine (D.mem_ambientNthPowersSubgroup_iff).2 ⟨Units.mk0 b hb0, ?_⟩
    apply Units.ext
    calc
      ((Units.mk0 b hb0 : Kˣ) ^ (n : ℕ) : K) = b ^ (n : ℕ) := rfl
      _ = a.1 := by
        apply (algebraMap K L).injective
        calc
          algebraMap K L (b ^ (n : ℕ)) = (D.root a : L) ^ (n : ℕ) := by
            rw [map_pow, hb]
          _ = algebraMap K L (a.1 : K) := congrArg Units.val (D.root_pow_eq_map a)
  · exact D.ambientNthPowersSubgroup_le_ker hfixed

def RadicalQuotient : Type _ :=
  D.carrier ⧸ D.ambientNthPowersSubgroup

instance radicalQuotient_commGroupInstance : CommGroup D.RadicalQuotient := by
  change CommGroup (D.carrier ⧸ D.ambientNthPowersSubgroup)
  infer_instance

def radicalQuotientMulEquiv :
    D.RadicalQuotient ≃* (D.carrier ⧸ D.ambientNthPowersSubgroup) :=
  MulEquiv.refl _

def radicalQuotientMk : D.carrier →* D.RadicalQuotient :=
  QuotientGroup.mk' D.ambientNthPowersSubgroup

@[simp]
theorem radicalQuotientMk_apply (a : D.carrier) :
    D.radicalQuotientMulEquiv (D.radicalQuotientMk a) =
      (QuotientGroup.mk a : D.carrier ⧸ D.ambientNthPowersSubgroup) :=
  rfl

@[simp]
theorem radicalQuotientMk_eq_one_iff (a : D.carrier) :
    D.radicalQuotientMk a = 1 ↔ a ∈ D.ambientNthPowersSubgroup := by
  change
    (QuotientGroup.mk' D.ambientNthPowersSubgroup) a = 1 ↔
      a ∈ D.ambientNthPowersSubgroup
  exact QuotientGroup.eq_one_iff a

@[simp]
theorem radicalQuotientMk_eq_iff (a b : D.carrier) :
    D.radicalQuotientMk a = D.radicalQuotientMk b ↔
      a / b ∈ D.ambientNthPowersSubgroup := by
  change
    (QuotientGroup.mk' D.ambientNthPowersSubgroup) a =
        (QuotientGroup.mk' D.ambientNthPowersSubgroup) b ↔
      a / b ∈ D.ambientNthPowersSubgroup
  exact QuotientGroup.eq_iff_div_mem

theorem radicalQuotientMk_surjective :
    Function.Surjective D.radicalQuotientMk := by
  change Function.Surjective
    (QuotientGroup.mk' D.ambientNthPowersSubgroup)
  exact QuotientGroup.mk'_surjective D.ambientNthPowersSubgroup

protected theorem radicalQuotient_inductionOn
    {motive : D.RadicalQuotient → Prop} (q : D.RadicalQuotient)
    (mk : ∀ a : D.carrier, motive (D.radicalQuotientMk a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

def radicalQuotientLift {M : Type*} [Group M]
    (f : D.carrier →* M)
    (hf : D.ambientNthPowersSubgroup ≤ MonoidHom.ker f) :
    D.RadicalQuotient →* M :=
  (QuotientGroup.lift D.ambientNthPowersSubgroup f hf).comp
    D.radicalQuotientMulEquiv.toMonoidHom

@[simp]
theorem radicalQuotientLift_mk {M : Type*} [Group M]
    (f : D.carrier →* M)
    (hf : D.ambientNthPowersSubgroup ≤ MonoidHom.ker f)
    (a : D.carrier) :
    D.radicalQuotientLift f hf (D.radicalQuotientMk a) = f a :=
  rfl

def quotientKummerCharacterWithoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.RadicalQuotient →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  D.radicalQuotientLift (D.kummerCharacterWithoutSection hfixed)
    (D.ambientNthPowersSubgroup_le_ker hfixed)

@[simp] theorem quotientKummerCharacterWithoutSection_mk (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.quotientKummerCharacterWithoutSection hfixed
        (D.radicalQuotientMk a) =
      D.kummerCharacterWithoutSection hfixed a :=
  D.radicalQuotientLift_mk _ _ a

theorem quotientKummerCharacterWithoutSection_injective
    [IsGalois K L]
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Function.Injective (D.quotientKummerCharacterWithoutSection hfixed) := by
  intro q
  refine D.radicalQuotient_inductionOn
    (motive := fun q => ∀ r,
      D.quotientKummerCharacterWithoutSection hfixed q =
          D.quotientKummerCharacterWithoutSection hfixed r →
        q = r)
    q ?_
  intro a r
  refine D.radicalQuotient_inductionOn
    (motive := fun r =>
      D.quotientKummerCharacterWithoutSection hfixed
          (D.radicalQuotientMk a) =
          D.quotientKummerCharacterWithoutSection hfixed r →
        D.radicalQuotientMk a = r)
    r ?_
  intro b hab
  apply (D.radicalQuotientMk_eq_iff a b).2
  rw [← D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
  have hab' : D.kummerCharacterWithoutSection hfixed a =
      D.kummerCharacterWithoutSection hfixed b := by
    simpa using hab
  rw [MonoidHom.mem_ker, map_div, hab']
  exact div_self' (D.kummerCharacterWithoutSection hfixed b)

end RadicalDatum
end RadicalQuotient

end KummerTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PolynomialRootProximity
section
noncomputable section

open scoped Polynomial

universe u

namespace Polynomial.Splits

private theorem addVal_multiset_prod_le
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {α : Type*} (s : Multiset α) (f g : α → R)
    (h :
      ∀ z ∈ s,
        IsDiscreteValuationRing.addVal R (f z) ≤
          IsDiscreteValuationRing.addVal R (g z)) :
    IsDiscreteValuationRing.addVal R ((s.map f).prod) ≤
      IsDiscreteValuationRing.addVal R ((s.map g).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
      simp
  | @cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons,
        IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_mul]
      apply add_le_add
      · exact h z (by simp)
      · apply ih
        intro t ht
        exact h t (by simp [ht])

theorem exists_root_addVal_eval_le_sub_add_derivative
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : R[X]) (hs : p.Splits) (hm : p.Monic)
    (hdeg : p.natDegree ≠ 0) (x : R) :
    ∃ y, y ∈ p.roots ∧
      IsDiscreteValuationRing.addVal R (p.eval x) ≤
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R (p.derivative.eval y) := by
  classical
  have hroots : p.roots ≠ 0 := by
    intro hzero
    apply hdeg
    simpa [hzero] using hs.natDegree_eq_card_roots
  obtain ⟨y, hy, hymax⟩ :=
    Multiset.exists_max_image
      (s := p.roots)
      (fun z => IsDiscreteValuationRing.addVal R (x - z)) hroots
  have hfactor :
      ∀ z ∈ p.roots.erase y,
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (y - z) := by
    intro z hz
    have hzroot : z ∈ p.roots :=
      Multiset.mem_of_mem_erase hz
    have hmax :
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (x - y) :=
      hymax z hzroot
    have hneg :
        IsDiscreteValuationRing.addVal R (y - x) =
          IsDiscreteValuationRing.addVal R (x - y) := by
      have hsub : y - x = -(x - y) := by ring
      rw [hsub, (IsDiscreteValuationRing.addVal R).map_neg]
    have hmax' :
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (y - x) := by
      rw [hneg]
      exact hmax
    have hultra :=
      IsDiscreteValuationRing.addVal_add
        (R := R) (a := y - x) (b := x - z)
    have hsum : (y - x) + (x - z) = y - z := by
      ring
    rw [min_eq_right hmax', hsum] at hultra
    exact hultra
  have hprod :
      IsDiscreteValuationRing.addVal R
          (((p.roots.erase y).map (x - ·)).prod) ≤
        IsDiscreteValuationRing.addVal R
          (((p.roots.erase y).map (y - ·)).prod) :=
    addVal_multiset_prod_le (p.roots.erase y)
      (x - ·) (y - ·) hfactor
  have hroot_prod :
      ((p.roots.map (x - ·)).prod) =
        (x - y) * (((p.roots.erase y).map (x - ·)).prod) := by
    calc
      ((p.roots.map (x - ·)).prod) =
          (((y ::ₘ p.roots.erase y).map (x - ·)).prod) :=
        congrArg (fun s : Multiset R => (s.map (x - ·)).prod)
          (Multiset.cons_erase hy).symm
      _ = (x - y) * (((p.roots.erase y).map (x - ·)).prod) := by
        rw [Multiset.map_cons, Multiset.prod_cons]
  refine ⟨y, hy, ?_⟩
  calc
    IsDiscreteValuationRing.addVal R (p.eval x) =
        IsDiscreteValuationRing.addVal R
          ((p.roots.map (x - ·)).prod) := by
            rw [hs.eval_eq_prod_roots_of_monic hm]
    _ =
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (((p.roots.erase y).map (x - ·)).prod) := by
              rw [hroot_prod, IsDiscreteValuationRing.addVal_mul]
    _ ≤
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (((p.roots.erase y).map (y - ·)).prod) := add_le_add (le_refl _) hprod
    _ =
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (p.derivative.eval y) := by
              rw [hs.eval_root_derivative hm hy]

end Polynomial.Splits

end
end

