import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book048LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book049LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
section
open scoped NumberField WithZero Classical
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

def primeToModulusIdeals (m : Modulus K) :
    Subgroup (FractionalIdealGroup K) where
  carrier := {I | ∀ v, v ∈ m.finitePart.support →
    FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0}
  one_mem' v _ := FractionalIdeal.count_one K v
  mul_mem' {I J} hI hJ v hv := by
    rw [Units.val_mul,
      FractionalIdeal.count_mul K v (Units.ne_zero I) (Units.ne_zero J),
      hI v hv, hJ v hv, add_zero]
  inv_mem' {I} hI v hv := by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K v,
      hI v hv, neg_zero]

@[simp]
theorem mem_primeToModulusIdeals_iff
    (m : Modulus K) (I : FractionalIdealGroup K) :
    I ∈ primeToModulusIdeals m ↔
      ∀ v, v ∈ m.finitePart.support →
        FractionalIdeal.count K v
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 :=
  Iff.rfl

def primeToModulusIdeal
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    primeToModulusIdeals m :=
  ⟨FractionalIdealGroup.prime v, by
    intro w hw
    have hwv : w ≠ v := by
      intro h
      exact hv (h ▸ hw)
    change
      FractionalIdeal.count K w
          (v.asIdeal :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        0
    exact
      FractionalIdeal.count_maximal_coprime
        K w hwv.symm⟩

@[simp]
theorem primeToModulusIdeal_coe
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    (primeToModulusIdeal m v hv :
        FractionalIdealGroup K) =
      FractionalIdealGroup.prime v :=
  rfl

def finitePrimeToModulusSubgroup (m : Modulus K) :
    Subgroup (FiniteIdeleGroup K) where
  carrier := {a | ∀ v, v ∈ m.finitePart.support →
    a v ∈ localHigherUnitGroup v (m.finitePart v)}
  one_mem' v _ := (localHigherUnitGroup v (m.finitePart v)).one_mem
  mul_mem' ha hb v hv :=
    (localHigherUnitGroup v (m.finitePart v)).mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv :=
    (localHigherUnitGroup v (m.finitePart v)).inv_mem (ha v hv)

def idelePrimeToModulusSubgroup (m : Modulus K) :
    Subgroup (IdeleGroup K) :=
  m.infiniteCongruenceSubgroup.prod
    (finitePrimeToModulusSubgroup m)

theorem localHigherUnitGroup_le_integralUnits
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localHigherUnitGroup v n ≤
      (v.adicCompletionIntegers K).units := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx
  obtain ⟨y, rfl, _⟩ := hx
  exact y.property

theorem fractionalIdeal_mem_primeToModulusIdeals
    (m : Modulus K) (a : IdeleGroup K)
    (ha : a ∈ idelePrimeToModulusSubgroup m) :
    IdeleGroup.fractionalIdeal a ∈ primeToModulusIdeals m := by
  intro v hv
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector a.2) :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
  rw [FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply]
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v (a.2 v)).2
  exact localHigherUnitGroup_le_integralUnits v (m.finitePart v) (ha.2 v hv)

def primeToIdealMap (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      primeToModulusIdeals m where
  toFun a :=
    ⟨IdeleGroup.fractionalIdeal a,
      fractionalIdeal_mem_primeToModulusIdeals m a a.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul _ _ _

def valuationVectorSectionPrimeTo
    (m : Modulus K)
  (e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    FiniteIdeleGroup K :=
  ⟨fun v =>
      if v ∈ m.finitePart.support then 1
      else FiniteIdeleGroup.chosenLocalOrderSection v (e v), by
    filter_upwards
      [m.finitePart.support.eventually_cofinite_notMem,
        e.support.eventually_cofinite_notMem] with v hvm he
    simp only [hvm, ↓reduceIte]
    apply (FiniteIdeleGroup.localOrder_eq_zero_iff v _).1
    rw [FiniteIdeleGroup.localOrder_chosenLocalOrderSection,
      Finsupp.notMem_support_iff.mp he]⟩

theorem valuationVector_valuationVectorSectionPrimeTo
    (m : Modulus K)
    (e : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (he : ∀ v, v ∈ m.finitePart.support → e v = 0) :
    FiniteIdeleGroup.valuationVector
        (valuationVectorSectionPrimeTo m e) =
      Multiplicative.ofAdd e := by
  apply Multiplicative.ext
  ext v
  rw [FiniteIdeleGroup.valuationVector_apply]
  by_cases hv : v ∈ m.finitePart.support
  · change
      (FiniteIdeleGroup.localOrder v
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v))).toAdd =
        e v
    rw [ite_eq_left hv, map_one]
    exact (he v hv).symm
  · change
      (FiniteIdeleGroup.localOrder v
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v))).toAdd =
        e v
    rw [ite_eq_right hv,
      FiniteIdeleGroup.localOrder_chosenLocalOrderSection]

theorem primeToIdealMap_surjective (m : Modulus K) :
    Function.Surjective (primeToIdealMap m) := by
  intro I
  let e : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
    FractionalIdealGroup.countVector (I : FractionalIdealGroup K)
  have he : ∀ v, v ∈ m.finitePart.support → e v = 0 := by
    intro v hv
    exact I.property v hv
  let a : IdeleGroup K :=
    (1, valuationVectorSectionPrimeTo m e)
  have ha : a ∈ idelePrimeToModulusSubgroup m := by
    constructor
    · exact m.infiniteCongruenceSubgroup.one_mem
    · intro v hv
      change
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v)) ∈
            localHigherUnitGroup v (m.finitePart v)
      rw [ite_eq_left hv]
      exact (localHigherUnitGroup v (m.finitePart v)).one_mem
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  apply FractionalIdealGroup.ext_count
  intro v
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector
          (valuationVectorSectionPrimeTo m e)) :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K v
        ((I : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [valuationVector_valuationVectorSectionPrimeTo m e he,
    FractionalIdealGroup.count_factorization]
  exact FractionalIdealGroup.countVector_apply I v

theorem ideleCongruenceSubgroup_le_primeTo
    (m : Modulus K) :
    m.ideleCongruenceSubgroup ≤
      idelePrimeToModulusSubgroup m := by
  intro a ha
  exact ⟨ha.1, fun v _ => ha.2 v⟩

def congruenceSubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  m.ideleCongruenceSubgroup.subgroupOf
    (idelePrimeToModulusSubgroup m)

theorem primeToIdealMap_ker (m : Modulus K) :
    (primeToIdealMap m).ker =
      congruenceSubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    have hintegral :
        (a : IdeleGroup K) ∈
          IdeleGroup.integralAtFinitePlaces (K := K) := by
      rw [← IdeleGroup.fractionalIdeal_ker,
        MonoidHom.mem_ker]
      exact congrArg Subtype.val
        (MonoidHom.mem_ker.mp ha)
    constructor
    · exact a.property.1
    · intro v
      by_cases hv : v ∈ m.finitePart.support
      · exact a.property.2 v hv
      · rw [Finsupp.notMem_support_iff.mp hv,
          localHigherUnitGroup_zero]
        exact hintegral v
  · intro ha
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change IdeleGroup.fractionalIdeal (a : IdeleGroup K) = 1
    rw [← MonoidHom.mem_ker,
      IdeleGroup.fractionalIdeal_ker]
    intro v
    exact localHigherUnitGroup_le_integralUnits v (m.finitePart v) (ha.2 v)

def quotientCongruenceEquivPrimeToIdeals (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        congruenceSubgroupInPrimeTo m ≃*
      primeToModulusIdeals m := by
  rw [← primeToIdealMap_ker m]
  exact QuotientGroup.quotientKerEquivOfSurjective
    (primeToIdealMap m) (primeToIdealMap_surjective m)

def principalSubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  Subgroup.comap (idelePrimeToModulusSubgroup m).subtype
    (IdeleGroup.principalSubgroup K)

def principalRayIdealSubgroup (m : Modulus K) :
    Subgroup (primeToModulusIdeals m) :=
  Subgroup.map (primeToIdealMap m)
    (principalSubgroupInPrimeTo m)

theorem mem_principalRayIdealSubgroup_iff
    (m : Modulus K) (I : primeToModulusIdeals m) :
    I ∈ principalRayIdealSubgroup m ↔
      ∃ x : Kˣ,
        ∃ _hx : IdeleGroup.principalIdele K x ∈
          idelePrimeToModulusSubgroup m,
        toPrincipalIdeal (𝓞 K) K x =
          (I : FractionalIdealGroup K) := by
  constructor
  · rintro ⟨a, ha, hmap⟩
    obtain ⟨x, hx⟩ := ha
    refine ⟨x, ?_, ?_⟩
    · rw [hx]
      exact a.property
    · have hval := congrArg Subtype.val hmap
      change IdeleGroup.fractionalIdeal (a : IdeleGroup K) =
        (I : FractionalIdealGroup K) at hval
      rw [← IdeleGroup.fractionalIdeal_principalIdele]
      exact (congrArg (IdeleGroup.fractionalIdeal (K := K)) hx).trans hval
  · rintro ⟨x, hx, hideal⟩
    let a : idelePrimeToModulusSubgroup m :=
      ⟨IdeleGroup.principalIdele K x, hx⟩
    have ha : a ∈ principalSubgroupInPrimeTo m := by
      change IdeleGroup.principalIdele K x ∈
        IdeleGroup.principalSubgroup K
      exact ⟨x, rfl⟩
    refine ⟨a, ha, ?_⟩
    apply Subtype.ext
    change IdeleGroup.fractionalIdeal
        (IdeleGroup.principalIdele K x) =
      (I : FractionalIdealGroup K)
    rw [IdeleGroup.fractionalIdeal_principalIdele, hideal]

abbrev IdealRayClassGroup (m : Modulus K) :=
  primeToModulusIdeals m ⧸ principalRayIdealSubgroup m

def idealRayProjection (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      IdealRayClassGroup m :=
  (QuotientGroup.mk' (principalRayIdealSubgroup m)).comp
    (primeToIdealMap m)

def raySubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  congruenceSubgroupInPrimeTo m ⊔
    principalSubgroupInPrimeTo m

theorem idealRayProjection_surjective (m : Modulus K) :
    Function.Surjective (idealRayProjection m) := by
  intro c
  obtain ⟨I, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (principalRayIdealSubgroup m) c
  obtain ⟨a, rfl⟩ := primeToIdealMap_surjective m I
  exact ⟨a, rfl⟩

theorem idealRayProjection_ker (m : Modulus K) :
    (idealRayProjection m).ker =
      raySubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    change QuotientGroup.mk'
        (principalRayIdealSubgroup m)
        (primeToIdealMap m a) = 1 at ha
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at ha
    obtain ⟨p, hp, hpa⟩ := ha
    let n : idelePrimeToModulusSubgroup m := a * p⁻¹
    have hn : n ∈ congruenceSubgroupInPrimeTo m := by
      rw [← primeToIdealMap_ker m, MonoidHom.mem_ker]
      change primeToIdealMap m (a * p⁻¹) = 1
      rw [map_mul, map_inv, hpa]
      simp
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup]
    refine ⟨n, hn, p, hp, ?_⟩
    dsimp [n]
    group
  · intro ha
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup] at ha
    obtain ⟨n, hn, p, hp, rfl⟩ := ha
    change QuotientGroup.mk'
        (principalRayIdealSubgroup m)
        (primeToIdealMap m (n * p)) = 1
    rw [map_mul]
    have hn' : primeToIdealMap m n = 1 :=
      MonoidHom.mem_ker.mp
        ((primeToIdealMap_ker m).symm ▸ hn)
    rw [hn', one_mul]
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨p, hp, rfl⟩

def quotientRaySubgroupEquivIdealRayClassGroup
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        raySubgroupInPrimeTo m ≃*
      IdealRayClassGroup m :=
  (QuotientGroup.quotientMulEquivOfEq
      (idealRayProjection_ker m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (idealRayProjection m)
      (idealRayProjection_surjective m))

@[simp]
theorem quotientRaySubgroupEquivIdealRayClassGroup_mk
    (m : Modulus K) (a : idelePrimeToModulusSubgroup m) :
    quotientRaySubgroupEquivIdealRayClassGroup m
        (QuotientGroup.mk' (raySubgroupInPrimeTo m) a) =
      idealRayProjection m a := by
  rw [quotientRaySubgroupEquivIdealRayClassGroup,
    MulEquiv.trans_apply, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (idealRayProjection m) a

abbrev ApproximationPlace (m : Modulus K) :=
  (↥m.finitePart.support) ⊕ InfinitePlace K

abbrev approximationAbsoluteValue (m : Modulus K) :
    ApproximationPlace m → AbsoluteValue K ℝ
  | Sum.inl v => NumberField.HeightOneSpectrum.adicAbv K v.1
  | Sum.inr w => w.1

theorem adicAbv_isNontrivial
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).IsNontrivial := by
  obtain ⟨x, hxv, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨algebraMap (𝓞 K) K x, ?_, ?_⟩
  · exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hx0
  · apply ne_of_lt
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem (K := K) v x).2 hxv

theorem adicAbv_not_isEquiv_of_ne
    {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w) :
    ¬ (NumberField.HeightOneSpectrum.adicAbv K v).IsEquiv
      (NumberField.HeightOneSpectrum.adicAbv K w) := by
  intro h
  have hnotle : ¬ v.asIdeal ≤ w.asIdeal := by
    intro hvw_le
    have htop_le : (⊤ : Ideal (𝓞 K)) ≤ w.asIdeal := by
      rw [← (v.isCoprime_of_ne w hvw).sup_eq]
      exact sup_le hvw_le le_rfl
    exact w.isPrime.ne_top (top_unique htop_le)
  obtain ⟨x, hxv, hxw⟩ := Set.not_subset.mp hnotle
  have hvlt :
      NumberField.HeightOneSpectrum.adicAbv K v
        (algebraMap (𝓞 K) K x) < 1 := by
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem (K := K) v x).2 hxv
  have hweq :
      NumberField.HeightOneSpectrum.adicAbv K w
        (algebraMap (𝓞 K) K x) = 1 := by
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := K) w x).2 hxw
  exact (ne_of_lt hvlt) (h.eq_one_iff.mpr hweq)

theorem adicAbv_not_isEquiv_infinitePlace
    (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (NumberField.HeightOneSpectrum.adicAbv K v).IsEquiv w.1 := by
  intro h
  have hle :
      w.1 ((2 : ℕ) : K) ≤ 1 :=
    h.le_one_iff.mp
      (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K v 2)
  have hw :
      w.1 ((2 : ℕ) : K) = (2 : ℝ) :=
    NumberField.InfinitePlace.map_natCast w 2
  have hfalse : (2 : ℝ) ≤ 1 := hw ▸ hle
  norm_num at hfalse

theorem approximationAbsoluteValue_isNontrivial
    (m : Modulus K) :
    ∀ i, (approximationAbsoluteValue m i).IsNontrivial
  | Sum.inl v => by
      change
        (NumberField.HeightOneSpectrum.adicAbv K v.1).IsNontrivial
      exact adicAbv_isNontrivial v.1
  | Sum.inr w => by
      change w.1.IsNontrivial
      exact w.isNontrivial

theorem approximationAbsoluteValue_pairwise
    (m : Modulus K) :
    Pairwise fun i j =>
      ¬ (approximationAbsoluteValue m i).IsEquiv
        (approximationAbsoluteValue m j) := by
  intro i j hij
  cases i with
  | inl v =>
      cases j with
      | inl w =>
          apply adicAbv_not_isEquiv_of_ne
          intro hvw
          apply hij
          exact congrArg Sum.inl (Subtype.ext hvw)
      | inr w =>
          exact adicAbv_not_isEquiv_infinitePlace v.1 w
  | inr v =>
      cases j with
      | inl w =>
          exact fun h =>
            adicAbv_not_isEquiv_infinitePlace w.1 v h.symm
      | inr w =>
          intro h
          apply hij
          congr
          change v.1.IsEquiv w.1 at h
          exact
            (InfinitePlace.eq_iff_isEquiv (K := K)).mpr h

abbrev approximationCompletion (m : Modulus K) :
    ApproximationPlace m → Type _
  | Sum.inl v => v.1.adicCompletion K
  | Sum.inr w => w.Completion

noncomputable instance approximationCompletionTopologicalSpace
    (m : Modulus K) (i : ApproximationPlace m) :
    TopologicalSpace (approximationCompletion m i) := by
  cases i <;> simp only [approximationCompletion] <;> infer_instance

def approximationCompletionMap (m : Modulus K) :
    ∀ i : ApproximationPlace m,
      WithAbs (approximationAbsoluteValue m i) →
        approximationCompletion m i
  | Sum.inl v =>
      fun x =>
        FinitePlace.embedding v.1
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v.1) x)
  | Sum.inr w => fun x => (x : w.Completion)

theorem denseRange_finiteApproximationCompletionMap
    (v : HeightOneSpectrum (𝓞 K)) :
    DenseRange
      (fun x :
          WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
        FinitePlace.embedding v
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x)) := by
  have hrange :
      Set.range
          (fun x :
              WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
            FinitePlace.embedding v
              (WithAbs.equiv
                (NumberField.HeightOneSpectrum.adicAbv K v) x)) =
        Set.range (algebraMap K (v.adicCompletion K)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact
        ⟨WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine
        ⟨(WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v)).symm x, ?_⟩
      rfl
  rw [DenseRange, hrange]
  exact v.denseRange_algebraMap K

theorem continuous_finiteApproximationCompletionMap
    (v : HeightOneSpectrum (𝓞 K)) :
    Continuous
      (fun x :
          WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
        FinitePlace.embedding v
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x)) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub,
    FinitePlace.norm_embedding]
  rfl

theorem denseRange_approximationCompletionMap
    (m : Modulus K) :
    ∀ i, DenseRange (approximationCompletionMap m i)
  | Sum.inl v => denseRange_finiteApproximationCompletionMap v.1
  | Sum.inr w =>
      NumberField.InfinitePlace.Completion.denseRange_coe w

theorem continuous_approximationCompletionMap
    (m : Modulus K) :
    ∀ i, Continuous (approximationCompletionMap m i)
  | Sum.inl v => continuous_finiteApproximationCompletionMap v.1
  | Sum.inr w =>
      NumberField.InfinitePlace.Completion.continuous_coe w

def approximationEmbedding (m : Modulus K) :
    K → (i : ApproximationPlace m) → approximationCompletion m i :=
  (Pi.map (approximationCompletionMap m)) ∘
    algebraMap K
      ((i : ApproximationPlace m) →
        WithAbs (approximationAbsoluteValue m i))

@[simp]
theorem approximationEmbedding_finite
    (m : Modulus K) (x : K) (v : ↥m.finitePart.support) :
    approximationEmbedding m x (Sum.inl v) =
      FinitePlace.embedding v.1 x :=
  rfl

@[simp]
theorem approximationEmbedding_infinite
    (m : Modulus K) (x : K) (w : InfinitePlace K) :
    approximationEmbedding m x (Sum.inr w) =
      (x : w.Completion) :=
  rfl

theorem denseRange_approximationEmbedding (m : Modulus K) :
    DenseRange (approximationEmbedding m) := by
  exact
    (DenseRange.piMap
      (denseRange_approximationCompletionMap m)).comp
      (AbsoluteValue.denseRange_algebraMap_pi
        (approximationAbsoluteValue_isNontrivial m)
        (approximationAbsoluteValue_pairwise m))
      (.piMap (continuous_approximationCompletionMap m))

def unitRatioSet
    {F : Type*} [Field F] (a : Fˣ) (U : Subgroup Fˣ) :
    Set F :=
  Units.val '' (fun y : Fˣ => a * y⁻¹) ⁻¹' (U : Set Fˣ)

theorem isOpen_unitRatioSet
    {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [ContinuousInv₀ F] [T1Space F]
    (a : Fˣ) (U : Subgroup Fˣ)
    (hU : IsOpen (U : Set Fˣ)) :
    IsOpen (unitRatioSet a U) := by
  apply IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap
  exact hU.preimage (continuous_const.mul continuous_inv)

theorem val_mem_unitRatioSet
    {F : Type*} [Field F] (a : Fˣ) (U : Subgroup Fˣ) :
    (a : F) ∈ unitRatioSet a U := by
  exact ⟨a, by simp, rfl⟩

def approximationTarget (m : Modulus K) (a : IdeleGroup K) :
    ∀ i : ApproximationPlace m, Set (approximationCompletion m i)
  | Sum.inl v =>
      unitRatioSet (a.2 v.1)
        (localHigherUnitGroup v.1 (m.finitePart v.1))
  | Sum.inr w =>
      unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w)
        (m.localInfiniteCongruenceSubgroup w)

theorem isOpen_approximationTarget
    (m : Modulus K) (a : IdeleGroup K) :
    ∀ i, IsOpen (approximationTarget m a i)
  | Sum.inl v => by
      change IsOpen
        (unitRatioSet (a.2 v.1)
          (localHigherUnitGroup v.1 (m.finitePart v.1)))
      exact isOpen_unitRatioSet _ _
        (isOpen_localHigherUnitGroup v.1 (m.finitePart v.1))
  | Sum.inr w => by
      change IsOpen
        (unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w)
          (m.localInfiniteCongruenceSubgroup w))
      apply isOpen_unitRatioSet _ _
      classical
      by_cases hw : w.IsReal
      · by_cases hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart
        · rw [Modulus.localInfiniteCongruenceSubgroup,
            dite_eq_left hw, dite_eq_left hmem]
          exact isOpen_infinitePositiveSubgroup w
        · rw [Modulus.localInfiniteCongruenceSubgroup,
            dite_eq_left hw, dite_eq_right hmem]
          exact isOpen_univ
      · rw [Modulus.localInfiniteCongruenceSubgroup, dite_eq_right hw]
        exact isOpen_univ

def approximationTargetPoint
    (m : Modulus K) (a : IdeleGroup K) :
    (i : ApproximationPlace m) → approximationCompletion m i
  | Sum.inl v => (a.2 v.1 : v.1.adicCompletion K)
  | Sum.inr w =>
      (ContinuousMulEquiv.piUnits a.1 w : w.Completion)

theorem approximationTargetPoint_mem
    (m : Modulus K) (a : IdeleGroup K) :
    approximationTargetPoint m a ∈
      Set.univ.pi (approximationTarget m a) := by
  intro i _hi
  cases i with
  | inl v =>
      exact val_mem_unitRatioSet _ _
  | inr w =>
      exact val_mem_unitRatioSet _ _

theorem exists_principal_quotient_mem_primeTo
    (m : Modulus K) (a : IdeleGroup K) :
    ∃ x : Kˣ,
      a * (IdeleGroup.principalIdele K x)⁻¹ ∈
        idelePrimeToModulusSubgroup m := by
  let U : Set
      ((i : ApproximationPlace m) → approximationCompletion m i) :=
    Set.univ.pi (approximationTarget m a)
  have hUOpen : IsOpen U := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_approximationTarget m a i
  have hUNonempty : U.Nonempty :=
    ⟨approximationTargetPoint m a,
      approximationTargetPoint_mem m a⟩
  obtain ⟨x, hx⟩ :=
    (denseRange_approximationEmbedding m).exists_mem_open
      hUOpen hUNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w₀)
        (m.localInfiniteCongruenceSubgroup w₀) at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_⟩
  constructor
  · apply
      (Modulus.mem_infiniteCongruenceSubgroup_iff_local m
        (a * (IdeleGroup.principalIdele K xu)⁻¹).1).2
    intro w
    have hw :=
      hx (Sum.inr w) (Set.mem_univ (Sum.inr w))
    change
      (x : w.Completion) ∈
        unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w)
          (m.localInfiniteCongruenceSubgroup w) at hw
    obtain ⟨y, hy, hyx⟩ := hw
    have hprincipal :
        ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w =
          y := by
      apply Units.ext
      calc
        ((ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w :
              w.Completionˣ) : w.Completion) =
            (xu : K) :=
          IdeleGroup.infiniteComponent_principalIdele xu w
        _ = (x : K) := rfl
        _ = (y : w.Completion) := hyx.symm
    change
      ContinuousMulEquiv.piUnits a.1 w *
          (ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w)⁻¹ ∈
        m.localInfiniteCongruenceSubgroup w
    rw [hprincipal]
    exact hy
  · intro v hv
    let vm : ↥m.finitePart.support := ⟨v, hv⟩
    have hvx :=
      hx (Sum.inl vm) (Set.mem_univ (Sum.inl vm))
    change
      FinitePlace.embedding v x ∈
        unitRatioSet (a.2 v)
          (localHigherUnitGroup v (m.finitePart v)) at hvx
    obtain ⟨y, hy, hyx⟩ := hvx
    have hprincipal :
        (IdeleGroup.principalIdele K xu).2 v = y := by
      apply Units.ext
      calc
        (((IdeleGroup.principalIdele K xu).2 v :
            (v.adicCompletion K)ˣ) : v.adicCompletion K) =
            (xu : K) :=
          IdeleGroup.finiteComponent_principalIdele xu v
        _ = (x : K) := rfl
        _ = (y : v.adicCompletion K) := hyx.symm
    change
      a.2 v *
          ((IdeleGroup.principalIdele K xu).2 v)⁻¹ ∈
        localHigherUnitGroup v (m.finitePart v)
    rw [hprincipal]
    exact hy

theorem idelePrimeToModulusSubgroup_sup_principalSubgroup
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  apply top_unique
  intro a _ha
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_primeTo m a
  rw [Subgroup.mem_sup]
  refine
    ⟨a * (IdeleGroup.principalIdele K x)⁻¹, hx,
      IdeleGroup.principalIdele K x, ⟨x, rfl⟩, ?_⟩
  group

def primeToRayClassProjection (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) :=
  (QuotientGroup.mk'
    (m.ideleCongruenceSubgroup ⊔
      IdeleGroup.principalSubgroup K)).comp
    (idelePrimeToModulusSubgroup m).subtype

theorem primeToRayClassProjection_ker (m : Modulus K) :
    (primeToRayClassProjection m).ker =
      raySubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    have hN :
        (a : IdeleGroup K) ∈
          m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K := by
      rw [← QuotientGroup.eq_one_iff]
      exact MonoidHom.mem_ker.mp ha
    rw [Subgroup.mem_sup] at hN
    obtain ⟨c, hc, p, hp, hcp⟩ := hN
    have hcA :
        c ∈ idelePrimeToModulusSubgroup m :=
      ideleCongruenceSubgroup_le_primeTo m hc
    have hpA :
        p ∈ idelePrimeToModulusSubgroup m := by
      have haA :
          (a : IdeleGroup K) ∈
            idelePrimeToModulusSubgroup m :=
        a.property
      have hmul :
          c⁻¹ * (a : IdeleGroup K) ∈
            idelePrimeToModulusSubgroup m :=
        (idelePrimeToModulusSubgroup m).mul_mem
          ((idelePrimeToModulusSubgroup m).inv_mem hcA) haA
      rw [← hcp] at hmul
      simpa using hmul
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup]
    refine
      ⟨⟨c, hcA⟩, ?_, ⟨p, hpA⟩, ?_, ?_⟩
    · exact hc
    · exact hp
    · apply Subtype.ext
      exact hcp
  · intro ha
    apply MonoidHom.mem_ker.mpr
    change
      QuotientGroup.mk'
          (m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K) =
        1
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup] at ha
    obtain ⟨c, hc, p, hp, rfl⟩ := ha
    apply
      (m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K).mul_mem
    · exact
        (show m.ideleCongruenceSubgroup ≤
            m.ideleCongruenceSubgroup ⊔
              IdeleGroup.principalSubgroup K from le_sup_left) hc
    · exact
      (show IdeleGroup.principalSubgroup K ≤
            m.ideleCongruenceSubgroup ⊔
              IdeleGroup.principalSubgroup K from le_sup_right) hp

theorem primeToRayClassProjection_surjective (m : Modulus K) :
    Function.Surjective (primeToRayClassProjection m) := by
  intro q
  refine q.inductionOn' ?_
  intro g
  have hg :
      g ∈ idelePrimeToModulusSubgroup m ⊔
        IdeleGroup.principalSubgroup K := by
    rw [idelePrimeToModulusSubgroup_sup_principalSubgroup m]
    exact Subgroup.mem_top g
  rw [Subgroup.mem_sup] at hg
  obtain ⟨a, ha, p, hp, hap⟩ := hg
  refine ⟨⟨a, ha⟩, ?_⟩
  change
    QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) a =
      QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) g
  rw [← hap, map_mul]
  have hpN :
      p ∈ m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K :=
    (show IdeleGroup.principalSubgroup K ≤
        m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K from le_sup_right) hp
  have hmkp :
      QuotientGroup.mk'
          (m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K) p =
        1 := by
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact hpN
  rw [hmkp]
  exact
    (mul_one
      (QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) a)).symm

def quotientRaySubgroupEquivIdeleRayQuotient
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        raySubgroupInPrimeTo m ≃*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) :=
  (QuotientGroup.quotientMulEquivOfEq
      (primeToRayClassProjection_ker m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (primeToRayClassProjection m)
      (primeToRayClassProjection_surjective m))

@[simp]
theorem quotientRaySubgroupEquivIdeleRayQuotient_mk
    (m : Modulus K) (a : idelePrimeToModulusSubgroup m) :
    quotientRaySubgroupEquivIdeleRayQuotient m
        (QuotientGroup.mk' (raySubgroupInPrimeTo m) a) =
      primeToRayClassProjection m a := by
  rw [quotientRaySubgroupEquivIdeleRayQuotient,
    MulEquiv.trans_apply, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (primeToRayClassProjection m) a

def rayClassGroupEquivIdealRayClassGroup
    (m : Modulus K) :
    RayClassGroup m ≃* IdealRayClassGroup m :=
  (rayClassGroupEquivIdeleQuotient m).trans
    ((quotientRaySubgroupEquivIdeleRayQuotient m).symm.trans
      (quotientRaySubgroupEquivIdealRayClassGroup m))

end RayClass
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

noncomputable def modulusOfFinset
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RayClass.Modulus K := by
  classical
  exact RayClass.Modulus.ofFinite
    (Finsupp.onFinset S
      (fun v => if v ∈ S then 1 else 0)
      (by
        intro v hv
        simpa using hv))

@[simp]
theorem modulusOfFinset_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) :
    (modulusOfFinset S).finitePart v = if v ∈ S then 1 else 0 := by
  classical
  rfl

@[simp]
theorem modulusOfFinset_support
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (modulusOfFinset S).finitePart.support = S := by
  classical
  ext v
  simp [modulusOfFinset, RayClass.Modulus.ofFinite]

def openLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ) :
    ∀ i : RayClass.ApproximationPlace m,
      Set (RayClass.approximationCompletion m i)
  | Sum.inl v => RayClass.unitRatioSet (a.2 v.1) (U v)
  | Sum.inr w =>
      RayClass.unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w) ⊤

theorem isOpen_openLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∀ i, IsOpen (openLocalCosetTarget m a U i)
  | Sum.inl v => by
      change IsOpen (RayClass.unitRatioSet (a.2 v.1) (U v))
      exact RayClass.isOpen_unitRatioSet _ _ (hU v)
  | Sum.inr w => by
      change IsOpen
        (RayClass.unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w) ⊤)
      exact RayClass.isOpen_unitRatioSet _ _ isOpen_univ

def openLocalCosetTargetPoint
    (m : RayClass.Modulus K) (a : IdeleGroup K) :
    (i : RayClass.ApproximationPlace m) →
      RayClass.approximationCompletion m i
  | Sum.inl v => (a.2 v.1 : v.1.adicCompletion K)
  | Sum.inr w =>
      (ContinuousMulEquiv.piUnits a.1 w : w.Completion)

theorem openLocalCosetTargetPoint_mem
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ) :
    openLocalCosetTargetPoint m a ∈
      Set.univ.pi (openLocalCosetTarget m a U) := by
  intro i _hi
  cases i with
  | inl v =>
      exact RayClass.val_mem_unitRatioSet _ _
  | inr w =>
      exact RayClass.val_mem_unitRatioSet _ _

theorem exists_principal_quotient_mem_openLocalSubgroups
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∃ x : Kˣ, ∀ v : ↥m.finitePart.support,
      a.2 v.1 *
          ((principalIdele K x).2 v.1)⁻¹ ∈ U v := by
  let W : Set
      ((i : RayClass.ApproximationPlace m) →
        RayClass.approximationCompletion m i) :=
    Set.univ.pi (openLocalCosetTarget m a U)
  have hWOpen : IsOpen W := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_openLocalCosetTarget m a U hU i
  have hWNonempty : W.Nonempty :=
    ⟨openLocalCosetTargetPoint m a,
      openLocalCosetTargetPoint_mem m a U⟩
  obtain ⟨x, hx⟩ :=
    (RayClass.denseRange_approximationEmbedding m).exists_mem_open
      hWOpen hWNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      RayClass.unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w₀) ⊤ at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_⟩
  intro v
  have hvx :=
    hx (Sum.inl v) (Set.mem_univ (Sum.inl v))
  change
    FinitePlace.embedding v.1 x ∈
      RayClass.unitRatioSet (a.2 v.1) (U v) at hvx
  obtain ⟨y, hy, hyx⟩ := hvx
  have hprincipal :
      (principalIdele K xu).2 v.1 = y := by
    apply Units.ext
    calc
      (((principalIdele K xu).2 v.1 :
          (v.1.adicCompletion K)ˣ) :
          v.1.adicCompletion K) =
          (xu : K) :=
        finiteComponent_principalIdele xu v.1
      _ = (x : K) := rfl
      _ = (y : v.1.adicCompletion K) := hyx.symm
  rw [hprincipal]
  exact hy

theorem exists_principal_quotient_mem_openLocalSubgroups_finset
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : IdeleGroup K)
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∃ x : Kˣ, ∀ v : ↥S,
      a.2 v.1 *
          ((principalIdele K x).2 v.1)⁻¹ ∈ U v := by
  let m : RayClass.Modulus K := modulusOfFinset S
  have hm : m.finitePart.support = S := by
    simp [m]
  let U' : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ :=
    fun v => U ⟨v.1, hm ▸ v.2⟩
  have hU' :
      ∀ v, IsOpen (U' v : Set (v.1.adicCompletion K)ˣ) :=
    fun v => hU ⟨v.1, hm ▸ v.2⟩
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_openLocalSubgroups
      m a U' hU'
  refine ⟨x, ?_⟩
  intro v
  have hv : v.1 ∈ m.finitePart.support := hm.symm ▸ v.2
  exact hx ⟨v.1, hv⟩

def openAllLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ) :
    ∀ i : RayClass.ApproximationPlace m,
      Set (RayClass.approximationCompletion m i)
  | Sum.inl v => RayClass.unitRatioSet (a.2 v.1) (U v)
  | Sum.inr w =>
      RayClass.unitRatioSet
        (IdeleGroup.infiniteComponent w a) (V w)

theorem isOpen_openAllLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∀ i, IsOpen
      (openAllLocalCosetTarget m a U V i)
  | Sum.inl v => by
      change IsOpen
        (RayClass.unitRatioSet (a.2 v.1) (U v))
      exact RayClass.isOpen_unitRatioSet _ _ (hU v)
  | Sum.inr w => by
      change IsOpen
        (RayClass.unitRatioSet
          (IdeleGroup.infiniteComponent w a) (V w))
      exact RayClass.isOpen_unitRatioSet _ _ (hV w)

theorem openLocalCosetTargetPoint_mem_all
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ) :
    openLocalCosetTargetPoint m a ∈
      Set.univ.pi
        (openAllLocalCosetTarget m a U V) := by
  intro i _hi
  cases i with
  | inl v =>
      exact RayClass.val_mem_unitRatioSet _ _
  | inr w =>
      exact RayClass.val_mem_unitRatioSet _ _

theorem exists_principal_quotient_mem_openAllLocalSubgroups
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∃ x : Kˣ,
      (∀ v : ↥m.finitePart.support,
        a.2 v.1 *
            ((principalIdele K x).2 v.1)⁻¹ ∈ U v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (principalIdele K x))⁻¹ ∈ V w) := by
  let W : Set
      ((i : RayClass.ApproximationPlace m) →
        RayClass.approximationCompletion m i) :=
    Set.univ.pi (openAllLocalCosetTarget m a U V)
  have hWOpen : IsOpen W := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_openAllLocalCosetTarget
        m a U V hU hV i
  have hWNonempty : W.Nonempty :=
    ⟨openLocalCosetTargetPoint m a,
      openLocalCosetTargetPoint_mem_all m a U V⟩
  obtain ⟨x, hx⟩ :=
    (RayClass.denseRange_approximationEmbedding m).exists_mem_open
      hWOpen hWNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      RayClass.unitRatioSet
        (IdeleGroup.infiniteComponent w₀ a)
        (V w₀) at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_, ?_⟩
  · intro v
    have hvx :=
      hx (Sum.inl v) (Set.mem_univ (Sum.inl v))
    change
      FinitePlace.embedding v.1 x ∈
        RayClass.unitRatioSet (a.2 v.1) (U v) at hvx
    obtain ⟨y, hy, hyx⟩ := hvx
    have hprincipal :
        (principalIdele K xu).2 v.1 = y := by
      apply Units.ext
      calc
        (((principalIdele K xu).2 v.1 :
            (v.1.adicCompletion K)ˣ) :
            v.1.adicCompletion K) =
            (xu : K) :=
          finiteComponent_principalIdele xu v.1
        _ = (x : K) := rfl
        _ = (y : v.1.adicCompletion K) := hyx.symm
    rw [hprincipal]
    exact hy
  · intro w
    have hwx :=
      hx (Sum.inr w) (Set.mem_univ (Sum.inr w))
    change
      (x : w.Completion) ∈
        RayClass.unitRatioSet
          (IdeleGroup.infiniteComponent w a)
          (V w) at hwx
    obtain ⟨y, hy, hyx⟩ := hwx
    have hprincipal :
        IdeleGroup.infiniteComponent w
            (principalIdele K xu) = y := by
      apply Units.ext
      calc
        ((IdeleGroup.infiniteComponent w
            (principalIdele K xu) : w.Completionˣ) :
            w.Completion) =
            (xu : K) :=
          infiniteComponent_principalIdele xu w
        _ = (x : K) := rfl
        _ = (y : w.Completion) := hyx.symm
    rw [hprincipal]
    exact hy

theorem exists_principal_quotient_mem_openAllLocalSubgroups_finset
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K)
    (U : ∀ v : ↥S,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∃ x : Kˣ,
      (∀ v : ↥S,
        a.2 v.1 *
            ((principalIdele K x).2 v.1)⁻¹ ∈ U v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (principalIdele K x))⁻¹ ∈ V w) := by
  let m : RayClass.Modulus K := modulusOfFinset S
  have hm : m.finitePart.support = S := by
    simp [m]
  let U' : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ :=
    fun v => U ⟨v.1, hm ▸ v.2⟩
  have hU' :
      ∀ v, IsOpen (U' v : Set (v.1.adicCompletion K)ˣ) :=
    fun v => hU ⟨v.1, hm ▸ v.2⟩
  obtain ⟨x, hfinite, hinfinite⟩ :=
    exists_principal_quotient_mem_openAllLocalSubgroups
      m a U' V hU' hV
  refine ⟨x, ?_, hinfinite⟩
  intro v
  have hv : v.1 ∈ m.finitePart.support := hm.symm ▸ v.2
  exact hfinite ⟨v.1, hv⟩

def finiteIdeleOfFinset
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    FiniteIdeleGroup K := by
  let f : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ :=
    fun v => if hv : v ∈ S then a ⟨v, hv⟩ else 1
  refine ⟨f, ?_⟩
  have haway :
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        v ∉ S := by
    rw [Filter.eventually_cofinite]
    convert S.finite_toSet using 1
    ext v
    simp
  filter_upwards [haway] with v hv
  change f v ∈ (v.adicCompletionIntegers K).units
  simp [f, hv]

@[simp]
theorem finiteIdeleOfFinset_apply_mem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : ↥S) :
    finiteIdeleOfFinset S a v.1 = a v := by
  classical
  change (if hv : v.1 ∈ S then a ⟨v.1, hv⟩ else 1) = a v
  exact dite_eq_left v.2

@[simp]
theorem finiteIdeleOfFinset_apply_notMem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    finiteIdeleOfFinset S a v = 1 := by
  classical
  change (if hmem : v ∈ S then a ⟨v, hmem⟩ else 1) =
    (1 : (v.adicCompletion K)ˣ)
  exact dite_eq_right hv

def ideleOfFiniteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    IdeleGroup K :=
  (1, finiteIdeleOfFinset S a)

@[simp]
theorem ideleOfFiniteLocalFamily_finiteComponent
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : ↥S) :
    (ideleOfFiniteLocalFamily S a).2 v.1 = a v :=
  finiteIdeleOfFinset_apply_mem S a v

def principalLocalQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ) :
    Kˣ →* (∀ v : ↥S, (v.1.adicCompletion K)ˣ ⧸ U v) :=
  MonoidHom.pi fun v =>
    (QuotientGroup.mk' (U v)).comp
      ((finiteComponent v.1).comp (principalIdele K))

@[simp]
theorem principalLocalQuotientMap_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (x : Kˣ) (v : ↥S) :
    principalLocalQuotientMap S U x v =
      QuotientGroup.mk' (U v) ((principalIdele K x).2 v.1) :=
  rfl

theorem principalLocalQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    Function.Surjective (principalLocalQuotientMap S U) := by
  intro q
  choose a ha using fun v : ↥S =>
    QuotientGroup.mk_surjective (q v)
  let α : IdeleGroup K :=
    ideleOfFiniteLocalFamily S a
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_openLocalSubgroups_finset
      S α U hU
  refine ⟨x, ?_⟩
  funext v
  rw [principalLocalQuotientMap_apply, ← ha v]
  apply Eq.symm
  apply (QuotientGroup.eq_iff_div_mem).2
  simpa [α, div_eq_mul_inv] using hx v

end IdeleGroup
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveUniformizer
section
noncomputable section

open scoped Polynomial

universe u v w x

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

private theorem
    isIntegral_mem_adjoin_of_powerBasis_minpoly_isEisensteinAt
    {R K' L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K'] [Field L]
    [Algebra R K'] [Algebra K' L] [Algebra R L]
    [IsScalarTower R K' L] [IsFractionRing R K']
    [FiniteDimensional K' L] [Algebra.IsSeparable K' L]
    (B : PowerBasis K' L) (pi : R) (hpi : Irreducible pi)
    (hBint : IsIntegral R B.gen)
    (hei : (minpoly R B.gen).IsEisensteinAt
      (Ideal.span ({pi} : Set R)))
    {z : L} (hzint : IsIntegral R z) :
    z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
  have hdiscInt :
      IsIntegral R (Algebra.discr K' B.basis) :=
    Algebra.discr_isIntegral K' (fun i => by
      simpa using hBint.pow (i : ℕ))
  obtain ⟨d, hd⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp hdiscInt
  have hd0 : d ≠ 0 := by
    intro hd0
    have hdisc0 : Algebra.discr K' B.basis ≠ 0 :=
      Algebra.discr_not_zero_of_basis K' B.basis
    apply hdisc0
    rw [← hd, hd0, map_zero]
  obtain ⟨m, unit, hdu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hpi
  have H :=
    Algebra.discr_mul_isIntegral_mem_adjoin K' hBint hzint
  rw [← hd, hdu, map_mul, map_pow] at H
  have Hpow :
      pi ^ m • z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
    have HR :
        ((↑unit : R) * pi ^ m) • z ∈
          Algebra.adjoin R ({B.gen} : Set L) := by
      rw [← IsScalarTower.algebraMap_smul K']
      simpa [map_mul, map_pow] using H
    have Hu :=
      Subalgebra.smul_mem
        (Algebra.adjoin R ({B.gen} : Set L)) HR (↑(unit⁻¹) : R)
    simpa [smul_smul, ← mul_assoc] using Hu
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpi)
    hBint hzint Hpow hei

private theorem
    integralClosure_adjoin_eq_top_of_powerBasis_minpoly_isEisensteinAt
    {R K' L A : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K'] [Field L] [CommRing A]
    [Algebra R K'] [Algebra K' L] [Algebra R L]
    [Algebra R A] [Algebra A L]
    [IsScalarTower R K' L] [IsScalarTower R A L]
    [IsFractionRing R K'] [FiniteDimensional K' L]
    [Algebra.IsSeparable K' L] [IsIntegralClosure A R L]
    (B : PowerBasis K' L) (pi : R) (hpi : Irreducible pi)
    (a : A) (ha : algebraMap A L a = B.gen)
    (hmap_injective : Function.Injective (algebraMap A L))
    (hBint : IsIntegral R B.gen)
    (hei : (minpoly R B.gen).IsEisensteinAt
      (Ideal.span ({pi} : Set R))) :
    Algebra.adjoin R ({a} : Set A) = ⊤ := by
  apply top_unique
  intro z _hz
  let j : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have hzint : IsIntegral R (j z) :=
    IsIntegralClosure.isIntegral_iff.mpr ⟨z, rfl⟩
  have hzfield :
      j z ∈ Algebra.adjoin R ({B.gen} : Set L) :=
    isIntegral_mem_adjoin_of_powerBasis_minpoly_isEisensteinAt
      B pi hpi hBint hei hzint
  have hmap :
      (Algebra.adjoin R ({a} : Set A)).map j =
        Algebra.adjoin R ({B.gen} : Set L) := by
    rw [AlgHom.map_adjoin_singleton]
    congr 2
  rw [← hmap] at hzfield
  rcases hzfield with ⟨y, hy, hyz⟩
  have hya : y = z := hmap_injective hyz
  exact hya ▸ hy

noncomputable def standardLubinTateLevelPowerBasis
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    PowerBasis K (standardLubinTateLevelField hπ n) :=
  IntermediateField.adjoin.powerBasis
    (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n)

noncomputable def standardLubinTateLevelGenerator
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateLevelField hπ n :=
  (standardLubinTateLevelPowerBasis hπ n).gen

@[simp]
theorem standardLubinTateLevelGenerator_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ((standardLubinTateLevelGenerator hπ n :
        standardLubinTateLevelField hπ n) : SeparableClosure K) =
      chosenStandardLubinTatePrimitiveRoot hπ n := by
  simp [standardLubinTateLevelGenerator,
    standardLubinTateLevelPowerBasis,
    IntermediateField.adjoin.powerBasis_gen]

theorem standardLubinTateLevelPowerBasis_minpoly
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    minpoly K (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitivePolynomialOverField F π n := by
  change
    minpoly K
        (IntermediateField.adjoin.powerBasis
          (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n)).gen =
      standardLubinTatePrimitivePolynomialOverField F π n
  rw [IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.minpoly_gen,
    ← standardLubinTatePrimitivePolynomialOverField_eq_minpoly hπ n]

theorem standardLubinTateLevelGenerator_aeval_primitivePolynomial
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Polynomial.aeval (standardLubinTateLevelGenerator hπ n)
        (standardLubinTatePrimitivePolynomial F π n) = 0 := by
  let Q := standardLubinTatePrimitivePolynomial F π n
  calc
    Polynomial.aeval (standardLubinTateLevelGenerator hπ n) Q =
        Polynomial.aeval (standardLubinTateLevelGenerator hπ n)
          (Q.map (algebraMap F.valuationSubring K)) := by
            symm
            exact Polynomial.aeval_map_algebraMap K
              (standardLubinTateLevelGenerator hπ n) Q
    _ = Polynomial.aeval (standardLubinTateLevelGenerator hπ n)
        (minpoly K (standardLubinTateLevelPowerBasis hπ n).gen) := by
          rw [standardLubinTateLevelPowerBasis_minpoly hπ n]
          rfl
    _ = 0 :=
      minpoly.aeval K (standardLubinTateLevelPowerBasis hπ n).gen

noncomputable local instance
    standardLubinTateLevelField_finiteDimensionalInstance
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

local instance standardLubinTateLevelField_isSeparableInstance
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra.IsSeparable K (standardLubinTateLevelField hπ n) :=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (F := K) (E := SeparableClosure K)).2
    (Algebra.IsSeparable.isSeparable K
      (chosenStandardLubinTatePrimitiveRoot hπ n))

theorem standardLubinTateLevelCompleteDVFData_exists
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ∃ target : CompleteDVF.{u, 0} (standardLubinTateLevelField hπ n),
      ∃ hExt : F.toCompleteDVF.valuation.HasExtension target.valuation,
        letI : F.toCompleteDVF.valuation.HasExtension target.valuation := hExt
        IsIntegralClosure target.valuationSubring F.valuationSubring
            (standardLubinTateLevelField hπ n) ∧
          degree F.toCompleteDVF.toDVF target.toDVF =
            ramificationIndex F.toCompleteDVF.toDVF target.toDVF *
              residueDegree F.toCompleteDVF.toDVF target.toDVF := by
  exact
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := standardLubinTateLevelField hπ n)
      F.toCompleteDVF

noncomputable def standardLubinTateLevelCompleteDVF
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteDVF.{u, 0} (standardLubinTateLevelField hπ n) :=
  Classical.choose (standardLubinTateLevelCompleteDVFData_exists hπ n)

theorem standardLubinTateLevelCompleteDVF_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateLevelCompleteDVF hπ n).valuation :=
  Classical.choose
    (Classical.choose_spec
      (standardLubinTateLevelCompleteDVFData_exists hπ n))

noncomputable instance
    standardLubinTateLevelCompleteDVF_hasExtensionInstance
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateLevelCompleteDVF hπ n).valuation :=
  standardLubinTateLevelCompleteDVF_hasExtension hπ n

local instance standardLubinTateLevelValuationSubring_isScalarTower
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsScalarTower F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      (standardLubinTateLevelField hπ n) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem standardLubinTateLevelCompleteDVF_isIntegralClosure
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsIntegralClosure
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      F.valuationSubring (standardLubinTateLevelField hπ n) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateLevelCompleteDVFData_exists hπ n))).1

theorem standardLubinTateLevelCompleteDVF_fundamentalIdentity
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    degree F.toCompleteDVF.toDVF
        (standardLubinTateLevelCompleteDVF hπ n).toDVF =
      ramificationIndex F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF *
        residueDegree F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateLevelCompleteDVFData_exists hπ n))).2

noncomputable instance
    standardLubinTateLevelValuationSubring_moduleFinite
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Module.Finite F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let : IsIntegralClosure
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      F.valuationSubring (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  let : IsFractionRing F.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) F.toCompleteDVF
  let : IsIntegrallyClosed F.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) F.toCompleteDVF
  let : IsNoetherianRing F.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) F.toCompleteDVF
  exact IsIntegralClosure.finite F.valuationSubring K
    (standardLubinTateLevelField hπ n)
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring

noncomputable def standardLubinTateLevelLocalField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    LocalField.{u, 0} (standardLubinTateLevelField hπ n) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  letI : FiniteDimensional F.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite F.toCompleteDVF target
  letI : Finite target.residueField :=
    Module.finite_of_finite F.residueField
  exact { toCompleteDVF := target }

theorem standardLubinTateLevelGenerator_isIntegral_over_valuationSubring
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsIntegral F.valuationSubring
      (standardLubinTateLevelGenerator hπ n) :=
  ⟨standardLubinTatePrimitivePolynomial F π n,
    standardLubinTatePrimitivePolynomial_monic F π n,
    standardLubinTateLevelGenerator_aeval_primitivePolynomial hπ n⟩

theorem standardLubinTatePrimitivePoint_minpoly
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    minpoly F.valuationSubring
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitivePolynomial F π n := by
  have hgen :
      IsIntegral F.valuationSubring
        (standardLubinTateLevelPowerBasis hπ n).gen := by
    simpa only [standardLubinTateLevelGenerator] using
      standardLubinTateLevelGenerator_isIntegral_over_valuationSubring
        hπ n
  apply Polynomial.map_injective
    (algebraMap F.valuationSubring K)
    (fun x y h => Subtype.ext h)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K
      hgen,
    standardLubinTateLevelPowerBasis_minpoly hπ n]
  rfl

theorem standardLubinTateLevelGenerator_mem_valuationSubring
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateLevelGenerator hπ n ∈
      (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring := by
  let : IsIntegralClosure
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      F.valuationSubring (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
        (R := F.valuationSubring)
        (B := standardLubinTateLevelField hπ n)).1
        (standardLubinTateLevelGenerator_isIntegral_over_valuationSubring
          hπ n) with
    ⟨z, hz⟩
  change
    (standardLubinTateLevelCompleteDVF hπ n).valuation
        (standardLubinTateLevelGenerator hπ n) ≤ 1
  rw [← hz]
  exact z.property

noncomputable def standardLubinTatePrimitivePointInteger
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  ⟨standardLubinTateLevelGenerator hπ n,
    standardLubinTateLevelGenerator_mem_valuationSubring hπ n⟩

@[simp]
theorem standardLubinTatePrimitivePointInteger_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePointInteger hπ n).val =
        standardLubinTateLevelGenerator hπ n :=
  rfl

theorem standardLubinTatePrimitivePointInteger_adjoin_eq_top
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra.adjoin F.valuationSubring
        ({standardLubinTatePrimitivePointInteger hπ n} :
          Set
            (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) =
      ⊤ := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsScalarTower F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      (standardLubinTateLevelField hπ n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsIntegralClosure
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
      F.valuationSubring (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  have hπIrreducible : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
  apply
    integralClosure_adjoin_eq_top_of_powerBasis_minpoly_isEisensteinAt
      (standardLubinTateLevelPowerBasis hπ n)
      π hπIrreducible
      (standardLubinTatePrimitivePointInteger hπ n)
      (by rfl)
      (fun x y h => Subtype.ext h)
      (standardLubinTateLevelGenerator_isIntegral_over_valuationSubring
        hπ n)
  rw [standardLubinTatePrimitivePoint_minpoly hπ n]
  rw [← F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ]
  exact standardLubinTatePrimitivePolynomial_isEisensteinAt hπ n

private noncomputable def
    standardLubinTatePrimitivePointIntegerToSeparableClosure
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      SeparableClosure K :=
  (standardLubinTateLevelField hπ n).val.toRingHom.comp
    (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring.subtype

private theorem
    standardLubinTatePrimitivePointIntegerToSeparableClosure_injective
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Function.Injective
      (standardLubinTatePrimitivePointIntegerToSeparableClosure hπ n) := by
  intro a b hab
  change
    (standardLubinTateLevelField hπ n).val
        a.val =
      (standardLubinTateLevelField hπ n).val
        b.val at hab
  apply Subtype.ext
  exact (standardLubinTateLevelField hπ n).val.injective hab

private theorem
    standardLubinTatePrimitivePointIntegerToSeparableClosure_comp_integerMap
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePointIntegerToSeparableClosure hπ n).comp
        (integerMap F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF) =
      (algebraMap K (SeparableClosure K)).comp
        (algebraMap F.valuationSubring K) := by
  apply RingHom.ext
  intro a
  change
    ((standardLubinTateLevelField hπ n).val
      ((integerMap F.toCompleteDVF.toDVF
        (standardLubinTateLevelCompleteDVF hπ n).toDVF) a :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring).val) =
      algebraMap K (SeparableClosure K)
        (algebraMap F.valuationSubring K a)
  rw [integerMap_apply]
  exact (standardLubinTateLevelField hπ n).val.commutes
    (algebraMap F.valuationSubring K a)

private theorem
    standardLubinTatePrimitivePointIntegerToSeparableClosure_apply
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitivePointIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointInteger hπ n) =
      chosenStandardLubinTatePrimitiveRoot hπ n := by
  change
    ((standardLubinTateLevelGenerator hπ n :
      standardLubinTateLevelField hπ n) : SeparableClosure K) =
        chosenStandardLubinTatePrimitiveRoot hπ n
  exact standardLubinTateLevelGenerator_coe hπ n

private theorem polynomial_eval₂_mem_ideal_of_coeff_mem
    {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (I : Ideal S) (P : Polynomial R) (z : S)
    (hcoeff : ∀ i, f (P.coeff i) ∈ I) :
    P.eval₂ f z ∈ I := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_right (z ^ i) I (hcoeff i)

theorem standardLubinTatePrimitivePointInteger_aeval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Polynomial.aeval (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePrimitivePolynomial F π n) = 0 := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let i : target.valuationSubring →ₐ[F.valuationSubring]
      standardLubinTateLevelField hπ n :=
    IsScalarTower.toAlgHom F.valuationSubring target.valuationSubring
      (standardLubinTateLevelField hπ n)
  apply Subtype.ext
  change
    i (Polynomial.aeval (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePolynomial F π n)) = i 0
  rw [← Polynomial.aeval_algHom_apply (f := i), map_zero]
  simpa [i] using
    standardLubinTateLevelGenerator_aeval_primitivePolynomial hπ n

set_option maxHeartbeats 1000000 in
private theorem
    standardLubinTatePrimitivePointInteger_addVal_and_ramificationIndex
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointInteger hπ n) = 1 ∧
      ramificationIndex F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF =
        degree F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF := by
  let base := F.toCompleteDVF
  let target := standardLubinTateLevelCompleteDVF hπ n
  let Q := standardLubinTatePrimitivePolynomial F π n
  let d :=
    (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  let e := ramificationIndex base.toDVF target.toDVF
  let f := residueDegree base.toDVF target.toDVF
  let p := base.maximalIdeal
  let P := target.maximalIdeal
  let j := integerMap base.toDVF target.toDVF
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let R := Q - Polynomial.X ^ d
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hdegree : degree base.toDVF target.toDVF = d := by
    simpa [base, target, d, degree] using
      standardLubinTateLevelField_finrank hπ n
  have hfund : d = e * f := by
    calc
      d = degree base.toDVF target.toDVF := hdegree.symm
      _ = e * f := by
        simpa [base, target, e, f] using
          standardLubinTateLevelCompleteDVF_fundamentalIdentity hπ n
  have he_ne : e ≠ 0 := by
    intro he
    apply hdne
    rw [hfund, he, zero_mul]
  have hf_ne : f ≠ 0 := by
    intro hf
    apply hdne
    rw [hfund, hf, mul_zero]
  have hele : e ≤ d := by
    rw [hfund]
    exact Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hf_ne)
  have hRmap : R.map F.residueMap = 0 := by
    change
      (standardLubinTatePrimitivePolynomial F π n -
        Polynomial.X ^ d).map F.residueMap = 0
    rw [Polynomial.map_sub,
      standardLubinTatePrimitivePolynomial_map_residue hπ n,
      Polynomial.map_pow, Polynomial.map_X, sub_self]
  have hRcoeff (i : ℕ) : R.coeff i ∈ p := by
    apply (base.residue_eq_zero_iff (R.coeff i)).1
    simpa [base, p] using
      congrArg (fun S : Polynomial F.residueField => S.coeff i) hRmap
  have hR_eval_mem_map :
      R.eval₂ j lambda ∈ Ideal.map j p :=
    polynomial_eval₂_mem_ideal_of_coeff_mem j (Ideal.map j p) R lambda
      (fun i => Ideal.mem_map_of_mem j (hRcoeff i))
  have hmap :
      Ideal.map j p = P ^ e := by
    simpa [base, target, p, P, j, e] using
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
  have hR_eval_mem_pow : R.eval₂ j lambda ∈ P ^ e := by
    rw [← hmap]
    exact hR_eval_mem_map
  have hR_eval_mem_P : R.eval₂ j lambda ∈ P :=
    by
      simpa only [pow_one] using
        Ideal.pow_le_pow_right (Nat.pos_of_ne_zero he_ne)
          hR_eval_mem_pow
  have hroot : Q.eval₂ j lambda = 0 := by
    simpa only [Polynomial.aeval_def, Q, j, lambda, base, target,
      integerMap] using
      standardLubinTatePrimitivePointInteger_aeval hπ n
  have hQdecomp : Q = Polynomial.X ^ d + R := by
    calc
      Q = (Q - Polynomial.X ^ d) + Polynomial.X ^ d :=
        (sub_add_cancel Q (Polynomial.X ^ d)).symm
      _ = Polynomial.X ^ d + R := by
        rw [add_comm]
  have hrootDecomp : lambda ^ d + R.eval₂ j lambda = 0 := by
    rw [hQdecomp, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] at hroot
    exact hroot
  have hlambdaPowMem : lambda ^ d ∈ P := by
    have heq : lambda ^ d = -(R.eval₂ j lambda) :=
      eq_neg_of_add_eq_zero_left hrootDecomp
    rw [heq]
    exact P.neg_mem hR_eval_mem_P
  have hPprime : P.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).isPrime
  have hlambdaMem : lambda ∈ P :=
    hPprime.mem_of_pow_mem d hlambdaPowMem
  have hdivCoeff (i : ℕ) : (R.divX.coeff i) ∈ p := by
    rw [Polynomial.coeff_divX]
    exact hRcoeff (i + 1)
  let tail := R.divX.eval₂ j lambda
  have htail_mem_map : tail ∈ Ideal.map j p :=
    polynomial_eval₂_mem_ideal_of_coeff_mem j (Ideal.map j p) R.divX
      lambda (fun i => Ideal.mem_map_of_mem j (hdivCoeff i))
  have htail_mem_pow : tail ∈ P ^ e := by
    rw [← hmap]
    exact htail_mem_map
  have hlambdaTailMem : lambda * tail ∈ P ^ (e + 1) := by
    rw [pow_succ]
    have hmul :
        tail * lambda ∈ P ^ e * P :=
      Ideal.mul_mem_mul htail_mem_pow hlambdaMem
    rwa [mul_comm tail lambda] at hmul
  have hRcoeffZero : R.coeff 0 = π := by
    change
      (standardLubinTatePrimitivePolynomial F π n -
        Polynomial.X ^ d).coeff 0 = π
    rw [Polynomial.coeff_sub,
      standardLubinTatePrimitivePolynomial_coeff_zero]
    simp only [Polynomial.coeff_X_pow, ite_eq_right hdne.symm, sub_zero]
  have hpiIrreducible : Irreducible π := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (base.maximalIdeal_eq_span_uniformizer hπ)
  have hconst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) = (e : ℕ∞) := by
    rw [hRcoeffZero]
    exact addVal_integerMap_eq_ramificationIndex_of_irreducible base target
      hpiIrreducible
  have hR_eval :
      R.eval₂ j lambda = j (R.coeff 0) + lambda * tail := by
    have h :=
      congrArg (Polynomial.eval₂ j lambda)
        (Polynomial.X_mul_divX_add R)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    calc
      R.eval₂ j lambda = lambda * tail + j (R.coeff 0) := by
        simpa [tail] using h.symm
      _ = j (R.coeff 0) + lambda * tail := add_comm _ _
  have htailVal :
      ((e + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (lambda * tail) :=
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (lambda * tail) (e + 1)).1 hlambdaTailMem
  have heCastLt :
      (e : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (lambda * tail) := by
    exact
      (show (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.lt_succ_self e).trans_le htailVal
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (lambda * tail) := by
    rw [hconst]
    exact ne_of_lt heCastLt
  have hRval :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j lambda) = (e : ℕ∞) := by
    rw [hR_eval,
      (IsDiscreteValuationRing.addVal target.valuationSubring).map_add_of_distinct_val
        hdistinct,
      hconst, min_eq_left]
    exact heCastLt.le
  have hpowEq :
      lambda ^ d = -(R.eval₂ j lambda) :=
    eq_neg_of_add_eq_zero_left hrootDecomp
  have hmul :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring lambda =
        (e : ℕ∞) := by
    calc
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring lambda =
          d • IsDiscreteValuationRing.addVal
            target.valuationSubring lambda := by
              rw [nsmul_eq_mul]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (lambda ^ d) := by
            symm
            exact IsDiscreteValuationRing.addVal_pow lambda d
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (-(R.eval₂ j lambda)) := by rw [hpowEq]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j lambda) :=
        (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg _
      _ = (e : ℕ∞) := hRval
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal target.valuationSubring lambda := by
    simpa using
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        lambda 1).1
        (by simpa only [pow_one] using hlambdaMem)
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring lambda ≤
        (d : ℕ∞) * 1 := by
    rw [hmul]
    have hcast : (e : ℕ∞) ≤ (d : ℕ∞) := by
      exact_mod_cast hele
    simpa using hcast
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have hlambdaVal :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda = 1 :=
    le_antisymm hvle honele
  have hed : e = d := by
    rw [hlambdaVal, mul_one] at hmul
    exact_mod_cast hmul.symm
  have heramDegree :
      ramificationIndex F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF =
        degree F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF := by
    simpa [base, target, e] using hed.trans hdegree.symm
  exact ⟨hlambdaVal, heramDegree⟩

theorem standardLubinTatePrimitivePointInteger_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointInteger hπ n) = 1 :=
  (standardLubinTatePrimitivePointInteger_addVal_and_ramificationIndex
    hπ n).1

theorem standardLubinTateLevel_ramificationIndex_eq_degree
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ramificationIndex F.toCompleteDVF.toDVF
        (standardLubinTateLevelCompleteDVF hπ n).toDVF =
      degree F.toCompleteDVF.toDVF
        (standardLubinTateLevelCompleteDVF hπ n).toDVF :=
  (standardLubinTatePrimitivePointInteger_addVal_and_ramificationIndex
    hπ n).2

theorem standardLubinTateUniformizerInteger_map_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {ϖ : F.valuationSubring}
    (hϖ : F.toCompleteDVF.valuation.IsUniformizer (ϖ : K))
    (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (integerMap F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF ϖ) =
      (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hϖIrreducible : Irreducible ϖ := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hϖ)
  have hdegree :
      degree F.toCompleteDVF.toDVF target.toDVF =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n := by
    simpa [target, degree] using
      standardLubinTateLevelField_finrank hπ n
  calc
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap F.toCompleteDVF.toDVF target.toDVF ϖ) =
        (ramificationIndex F.toCompleteDVF.toDVF target.toDVF : ℕ∞) :=
      addVal_integerMap_eq_ramificationIndex_of_irreducible
        F.toCompleteDVF target
        hϖIrreducible
    _ = (degree F.toCompleteDVF.toDVF target.toDVF : ℕ∞) := by
      rw [standardLubinTateLevel_ramificationIndex_eq_degree hπ n]
    _ = (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
      exact_mod_cast hdegree

theorem standardLubinTateBaseUniformizerInteger_map_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (integerMap F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF π) =
      (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) : ℕ∞) :=
  standardLubinTateUniformizerInteger_map_addVal hπ hπ n

theorem standardLubinTatePrimitivePointInteger_irreducible
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Irreducible (standardLubinTatePrimitivePointInteger hπ n) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hval :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda =
        IsDiscreteValuationRing.addVal target.valuationSubring varpi := by
    rw [standardLubinTatePrimitivePointInteger_addVal hπ n,
      IsDiscreteValuationRing.addVal_uniformizer hvarpi]
  exact
    ((IsDiscreteValuationRing.addVal_eq_iff_associated lambda varpi).1 hval).symm.irreducible
      hvarpi

theorem standardLubinTatePrimitivePoint_isUniformizer
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuation.IsUniformizer
      (standardLubinTatePrimitivePointInteger hπ n).val := by
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (standardLubinTateLevelCompleteDVF hπ n).valuation)
    (standardLubinTatePrimitivePointInteger_irreducible hπ n).maximalIdeal_eq

theorem standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Polynomial.eval₂
        (integerMap F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePolynomialIterate F π (n + 1)) = 0 := by
  apply
    standardLubinTatePrimitivePointIntegerToSeparableClosure_injective
      hπ n
  rw [map_zero, Polynomial.hom_eval₂,
    standardLubinTatePrimitivePointIntegerToSeparableClosure_comp_integerMap
      hπ n,
    standardLubinTatePrimitivePointIntegerToSeparableClosure_apply hπ n]
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      chosenStandardLubinTatePrimitiveRoot_iterate_succ_eq_zero hπ n

theorem standardLubinTatePrimitivePointInteger_iterate_ne_zero_of_le
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    {r : ℕ} (hr : r ≤ n) :
    Polynomial.eval₂
        (integerMap F.toCompleteDVF.toDVF
          (standardLubinTateLevelCompleteDVF hπ n).toDVF)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePolynomialIterate F π r) ≠ 0 := by
  intro hzero
  have hzeroMap :=
    congrArg
      (standardLubinTatePrimitivePointIntegerToSeparableClosure hπ n)
      hzero
  rw [map_zero, Polynomial.hom_eval₂,
    standardLubinTatePrimitivePointIntegerToSeparableClosure_comp_integerMap
      hπ n,
    standardLubinTatePrimitivePointIntegerToSeparableClosure_apply hπ n]
      at hzeroMap
  have hzeroSeparable :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π r).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) = 0 := by
    simpa only [
      standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
        hzeroMap
  have hnzero :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) = 0 := by
    calc
      (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) =
          (standardLubinTatePolynomialIterateOverSeparableClosure
            F π ((n - r) + r)).eval
              (chosenStandardLubinTatePrimitiveRoot hπ n) := by
                rw [Nat.sub_add_cancel hr]
      _ =
          (standardLubinTatePolynomialIterateOverSeparableClosure
            F π (n - r)).eval
              ((standardLubinTatePolynomialIterateOverSeparableClosure
                F π r).eval
                  (chosenStandardLubinTatePrimitiveRoot hπ n)) :=
        standardLubinTatePolynomialIterateOverSeparableClosure_eval_add
          F π (n - r) r
            (chosenStandardLubinTatePrimitiveRoot hπ n)
      _ =
          (standardLubinTatePolynomialIterateOverSeparableClosure
            F π (n - r)).eval 0 := by
              rw [hzeroSeparable]
      _ = 0 := by
        rw [standardLubinTatePolynomialIterateOverSeparableClosure,
          Polynomial.eval_zero_map,
          standardLubinTatePolynomialIterate_eval_zero, map_zero]
  exact chosenStandardLubinTatePrimitiveRoot_iterate_ne_zero hπ n hnzero

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.FormalModule.RecursiveCorrection
section
noncomputable section

open scoped BigOperators

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

noncomputable def monomialCorrection
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    MvPowerSeries σ F.valuationSubring :=
  MvPowerSeries.monomial d
    (correctionCoefficient hπ e ebar hH d hd)

noncomputable def correctedIntertwiner
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    MvPowerSeries σ F.valuationSubring :=
  H + monomialCorrection hπ e ebar hH d hd

private theorem degree_le_order_monomial
    {R : Type*} [CommRing R] {τ : Type*}
    (d : τ →₀ ℕ) (c : R) :
    (d.degree : ℕ∞) ≤ (MvPowerSeries.monomial d c).order := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPowerSeries.order_monomial_of_ne_zero hc]

private theorem natCast_le_order_pow_of_one_le_order
    {R : Type*} [CommRing R] {τ : Type*}
    (f : MvPowerSeries τ R) (n : ℕ)
    (hf : (1 : ℕ∞) ≤ f.order) :
    (n : ℕ∞) ≤ (f ^ n).order := by
  calc
    (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • f.order := nsmul_le_nsmul_right hf n
    _ ≤ (f ^ n).order := MvPowerSeries.le_order_pow n

private theorem le_order_finset_sum
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} {f : ι → MvPowerSeries τ R} {m : ℕ∞}
    (h : ∀ i ∈ s, m ≤ (f i).order) :
    m ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact
        (le_min
          (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
        MvPowerSeries.min_order_le_add

private theorem natCast_sum_le_order_finset_prod_pow
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} (f : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order) :
    ((∑ i ∈ s, n i : ℕ) : ℕ∞) ≤
      (∏ i ∈ s, (f i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      calc
        ((n i + ∑ j ∈ s, n j : ℕ) : ℕ∞) =
            (n i : ℕ∞) + ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
          norm_cast
        _ ≤ ((f i) ^ n i).order +
            (∏ j ∈ s, (f j) ^ n j).order := add_le_add
            (natCast_le_order_pow_of_one_le_order
              (f i) (n i) (hf i (Finset.mem_insert_self i s)))
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
        _ ≤ ((f i) ^ n i * ∏ j ∈ s, (f j) ^ n j).order :=
          MvPowerSeries.le_order_mul

private theorem order_sub_add_pred_le_order_pow_sub_pow
    {R : Type*} [CommRing R] {τ : Type*}
    (f g : MvPowerSeries τ R)
    (hf : (1 : ℕ∞) ≤ f.order)
    (hg : (1 : ℕ∞) ≤ g.order)
    (n : ℕ) :
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
      (f ^ n - g ^ n).order := by
  let q :=
    ∑ i ∈ Finset.range n, f ^ i * g ^ (n - 1 - i)
  have hq : ((n - 1 : ℕ) : ℕ∞) ≤ q.order := by
    apply le_order_finset_sum
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    calc
      ((n - 1 : ℕ) : ℕ∞) =
          (i : ℕ∞) + ((n - 1 - i : ℕ) : ℕ∞) := by
        norm_cast
        omega
      _ ≤ (f ^ i).order + (g ^ (n - 1 - i)).order := add_le_add
          (natCast_le_order_pow_of_one_le_order f i hf)
          (natCast_le_order_pow_of_one_le_order
            g (n - 1 - i) hg)
      _ ≤ (f ^ i * g ^ (n - 1 - i)).order :=
        MvPowerSeries.le_order_mul
  have hfactor :
      (f - g) * q = f ^ n - g ^ n := by
    exact (Commute.all f g).mul_geom_sum₂ n
  calc
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
        (f - g).order + q.order := add_le_add (le_refl _) hq
    _ ≤ ((f - g) * q).order :=
      MvPowerSeries.le_order_mul
    _ = (f ^ n - g ^ n).order :=
      congrArg (fun h : MvPowerSeries τ R => h.order) hfactor

private theorem natCast_sum_add_one_le_order_prod_pow_sub_prod_pow
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι}
    (f g : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hn : ∀ i ∈ s, n i ≠ 0)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order)
    (hg : ∀ i ∈ s, (1 : ℕ∞) ≤ (g i).order)
    (hfg : ∀ i ∈ s, (2 : ℕ∞) ≤ (f i - g i).order) :
    (((∑ i ∈ s, n i) + 1 : ℕ) : ℕ∞) ≤
      ((∏ i ∈ s, (f i) ^ n i) -
        ∏ i ∈ s, (g i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hni : n i ≠ 0 :=
        hn i (Finset.mem_insert_self i s)
      have hpowDifference :
          ((n i + 1 : ℕ) : ℕ∞) ≤
            ((f i) ^ n i - (g i) ^ n i).order := by
        calc
          ((n i + 1 : ℕ) : ℕ∞) =
              (2 : ℕ∞) + ((n i - 1 : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ (f i - g i).order +
              ((n i - 1 : ℕ) : ℕ∞) := add_le_add
              (hfg i (Finset.mem_insert_self i s)) (le_refl _)
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order :=
            order_sub_add_pred_le_order_pow_sub_pow
              (f i) (g i)
              (hf i (Finset.mem_insert_self i s))
              (hg i (Finset.mem_insert_self i s))
              (n i)
      have hprodF :
          ((∑ j ∈ s, n j : ℕ) : ℕ∞) ≤
            (∏ j ∈ s, (f j) ^ n j).order :=
        natCast_sum_le_order_finset_prod_pow f n
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hpowG :
          (n i : ℕ∞) ≤ ((g i) ^ n i).order :=
        natCast_le_order_pow_of_one_le_order
          (g i) (n i) (hg i (Finset.mem_insert_self i s))
      have hprodDifference :
          (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((∏ j ∈ s, (f j) ^ n j) -
              ∏ j ∈ s, (g j) ^ n j).order :=
        ih
          (fun j hj => hn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
      have hleft :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              ((n i + 1 : ℕ) : ℕ∞) +
                ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order +
              (∏ j ∈ s, (f j) ^ n j).order := add_le_add hpowDifference hprodF
          _ ≤ (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order :=
            MvPowerSeries.le_order_mul
      have hright :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              (n i : ℕ∞) +
                (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) := by
            norm_cast
          _ ≤ ((g i) ^ n i).order +
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j).order := add_le_add hpowG hprodDifference
          _ ≤ ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order :=
            MvPowerSeries.le_order_mul
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        Finset.prod_insert hi]
      rw [show
        (f i) ^ n i * (∏ j ∈ s, (f j) ^ n j) -
            (g i) ^ n i * (∏ j ∈ s, (g j) ^ n j) =
          ((f i) ^ n i - (g i) ^ n i) *
              (∏ j ∈ s, (f j) ^ n j) +
            (g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j) by ring]
      exact
        (le_min hleft hright).trans
          MvPowerSeries.min_order_le_add

private noncomputable def linearInVariable
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  MvPowerSeries.C π * MvPowerSeries.X i

omit [Fintype σ] in
private theorem linearInVariable_constantCoeff
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries.constantCoeff (linearInVariable π i) = 0 := by
  rw [linearInVariable, map_mul,
    MvPowerSeries.constantCoeff_C,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_X, mul_zero]

private theorem linearInVariable_hasSubst
    (π : F.valuationSubring) :
    MvPowerSeries.HasSubst (linearInVariable (σ := σ) π) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero
    (linearInVariable_constantCoeff π)

omit [Fintype σ] in
private theorem one_le_order_inVariable
    (ebar : LubinTateSeries F π) (i : σ) :
    (1 : ℕ∞) ≤ (inVariable ebar i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (constantCoeff_inVariable ebar i)

omit [Fintype σ] in
private theorem one_le_order_linearInVariable
    (π : F.valuationSubring) (i : σ) :
    (1 : ℕ∞) ≤ (linearInVariable π i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (linearInVariable_constantCoeff π i)

omit [Fintype σ] in
private theorem two_le_order_inVariable_sub_linearInVariable
    (ebar : LubinTateSeries F π) (i : σ) :
    (2 : ℕ∞) ≤ (inVariable ebar i - linearInVariable π i).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hdNat : d.degree < 2 := by
    exact_mod_cast hd
  rw [map_sub]
  by_cases hdi : d = Finsupp.single i (d i)
  · by_cases hzero : d i = 0
    · have hd0 : d = 0 := by
        rw [hdi, hzero]
        simp
      subst d
      simp [inVariable, linearInVariable,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.constantCoeff_eq_zero]
    · have hone : d i = 1 := by
        rw [hdi, Finsupp.degree_single] at hdNat
        omega
      have hd1 : d = Finsupp.single i 1 := by
        rw [hdi, hone]
      subst d
      simp [inVariable, linearInVariable,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.coeff_one_eq_uniformizer]
  · have hsingle : d ≠ Finsupp.single i 1 := by
      intro h
      apply hdi
      rw [h]
      simp
    simp [inVariable, linearInVariable,
      PowerSeries.coeff_subst_single, hdi,
      MvPowerSeries.coeff_X, hsingle]

private theorem degree_add_one_le_order_subst_monomial_sub_linear
    (ebar : LubinTateSeries F π)
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    ((d.degree + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c) -
        MvPowerSeries.subst (linearInVariable (σ := σ) π)
          (MvPowerSeries.monomial d c)).order := by
  have hprod :
      ((d.degree + 1 : ℕ) : ℕ∞) ≤
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n => (linearInVariable π i) ^ n)).order := by
    simpa only [Finsupp.prod, Finsupp.degree_apply] using
      natCast_sum_add_one_le_order_prod_pow_sub_prod_pow
        (s := d.support)
        (fun i : σ => inVariable ebar i)
        (linearInVariable (σ := σ) π)
        (fun i => d i)
        (fun i hi => Finsupp.mem_support_iff.mp hi)
        (fun i _ => one_le_order_inVariable ebar i)
        (fun i _ => one_le_order_linearInVariable π i)
        (fun i _ =>
          two_le_order_inVariable_sub_linearInVariable ebar i)
  rw [
    MvPowerSeries.subst_monomial
      (inVariable_hasSubst ebar) d c,
    MvPowerSeries.subst_monomial
      (linearInVariable_hasSubst (σ := σ) π) d c,
    ← MvPowerSeries.c_eq_algebraMap]
  rw [show
    MvPowerSeries.C c *
          d.prod (fun i n => (inVariable ebar i) ^ n) -
        MvPowerSeries.C c *
          d.prod (fun i n => (linearInVariable π i) ^ n) =
      c •
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n => (linearInVariable π i) ^ n)) by
    rw [MvPowerSeries.smul_eq_C_mul]
    ring]
  exact hprod.trans MvPowerSeries.le_order_smul

omit [Fintype σ] in
private theorem coeff_subst_linearInVariable_monomial
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    MvPowerSeries.coeff d
        (MvPowerSeries.subst (linearInVariable (σ := σ) π)
          (MvPowerSeries.monomial d c)) =
      π ^ d.degree * c := by
  have hlinear :
      (Function.const σ π •
          (MvPowerSeries.X :
            σ → MvPowerSeries σ F.valuationSubring)) =
        linearInVariable (σ := σ) π := by
    funext i
    simp [linearInVariable, MvPowerSeries.smul_eq_C_mul]
  rw [← hlinear, ← MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_monomial_same]
  simp only [Finsupp.prod, Function.const_apply,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

private theorem coeff_subst_inVariables_monomial
    (ebar : LubinTateSeries F π)
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    MvPowerSeries.coeff d
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c)) =
      π ^ d.degree * c := by
  have horder :=
    degree_add_one_le_order_subst_monomial_sub_linear ebar d c
  have hlt :
      (d.degree : ℕ∞) <
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
            (MvPowerSeries.monomial d c) -
          MvPowerSeries.subst (linearInVariable (σ := σ) π)
            (MvPowerSeries.monomial d c)).order :=
    by
      have hdegree_lt :
          (d.degree : ℕ∞) < ((d.degree + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self d.degree
      exact hdegree_lt.trans_le horder
  have hcoeff :=
    MvPowerSeries.coeff_of_lt_order hlt
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [hcoeff, coeff_subst_linearInVariable_monomial]

private theorem coeff_subst_inVariables_add_monomial
    (ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring)
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    MvPowerSeries.coeff d
        (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i)
          (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff d
          (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H) +
        π ^ d.degree * c := by
  rw [
    MvPowerSeries.subst_add (inVariable_hasSubst ebar),
    map_add,
    coeff_subst_inVariables_monomial]

private theorem constantCoeff_monomial_eq_zero
    {R : Type*} [CommRing R] {τ : Type*}
    {d : τ →₀ ℕ} (hd : d ≠ 0) (c : R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.monomial d c) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial_ne]
  exact Ne.symm hd

private theorem coeff_pow_add_monomial_sub_pow
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (d : τ →₀ ℕ) (hd : 2 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff d
        ((H + MvPowerSeries.monomial d c) ^ n - H ^ n) =
      if n = 1 then c else 0 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  by_cases hn : n = 1
  · subst n
    simp [MvPowerSeries.coeff_monomial_same]
  · rcases n with _ | n
    · simp
    · have hn0 : n ≠ 0 := by
        intro h
        apply hn
        omega
      let M := MvPowerSeries.monomial d c
      let A := H + M
      have hMconstant :
          MvPowerSeries.constantCoeff M = 0 :=
        constantCoeff_monomial_eq_zero hd0 c
      have hAconstant :
          MvPowerSeries.constantCoeff A = 0 := by
        simp [A, hH, hMconstant]
      have hHorder : (1 : ℕ∞) ≤ H.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hH
      have hAorder : (1 : ℕ∞) ≤ A.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hAconstant
      have hpow :
          M.order + (n : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        simpa [A, M, add_sub_cancel_left] using
          order_sub_add_pred_le_order_pow_sub_pow
            A H hAorder hHorder (n + 1)
      have hdegree : (d.degree : ℕ∞) ≤ M.order :=
        degree_le_order_monomial d c
      have hn' : (1 : ℕ∞) ≤ (n : ℕ∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have horder :
          ((d.degree + 1 : ℕ) : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        calc
          ((d.degree + 1 : ℕ) : ℕ∞) =
              (d.degree : ℕ∞) + 1 := by norm_cast
          _ ≤ M.order + (n : ℕ∞) := add_le_add hdegree hn'
          _ ≤ (A ^ (n + 1) - H ^ (n + 1)).order :=
            hpow
      have hlt :
          (d.degree : ℕ∞) <
            (A ^ (n + 1) - H ^ (n + 1)).order :=
        by
          have hdegree_lt :
              (d.degree : ℕ∞) < ((d.degree + 1 : ℕ) : ℕ∞) := by
            exact_mod_cast Nat.lt_succ_self d.degree
          exact hdegree_lt.trans_le horder
      have hzero := MvPowerSeries.coeff_of_lt_order hlt
      simpa [A, M, hn0] using hzero

private theorem coeff_pow_add_monomial
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (d : τ →₀ ℕ) (hd : 2 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff d
        ((H + MvPowerSeries.monomial d c) ^ n) =
      MvPowerSeries.coeff d (H ^ n) +
        if n = 1 then c else 0 := by
  have h :=
    coeff_pow_add_monomial_sub_pow hH d hd c n
  rw [map_sub, sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

private theorem coeff_subst_lubinTateSeries_add_monomial
    (e : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff d
        (PowerSeries.subst
          (H + MvPowerSeries.monomial d c)
          e.toPowerSeries) =
      MvPowerSeries.coeff d
          (PowerSeries.subst H e.toPowerSeries) +
        π * c := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  have hMconstant :
      MvPowerSeries.constantCoeff
          (MvPowerSeries.monomial d c) = 0 :=
    constantCoeff_monomial_eq_zero hd0 c
  have hHconstant :
      MvPowerSeries.constantCoeff H = 0 :=
    hH.constantCoeff_eq_zero
  have hnewSubst :
      PowerSeries.HasSubst
        (H + MvPowerSeries.monomial d c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp [hHconstant, hMconstant])
  let oldTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      MvPowerSeries.coeff d (H ^ n)
  let deltaTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      if n = 1 then c else 0
  have hold : Function.HasFiniteSupport oldTerm := by
    simpa only [oldTerm] using
      PowerSeries.coeff_subst_finite hH.hasSubst e.toPowerSeries d
  have hdelta : Function.HasFiniteSupport deltaTerm := by
    rw [Function.HasFiniteSupport]
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hn
    simp [deltaTerm, hne]
  rw [
    PowerSeries.coeff_subst hnewSubst e.toPowerSeries d,
    PowerSeries.coeff_subst hH.hasSubst e.toPowerSeries d]
  calc
    ∑ᶠ n : ℕ,
        PowerSeries.coeff n e.toPowerSeries •
          MvPowerSeries.coeff d
            ((H + MvPowerSeries.monomial d c) ^ n) =
        ∑ᶠ n : ℕ, (oldTerm n + deltaTerm n) := by
      apply finsum_congr
      intro n
      rw [coeff_pow_add_monomial hHconstant d hd c n,
        smul_add]
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        ∑ᶠ n : ℕ, deltaTerm n :=
      finsum_add_distrib hold hdelta
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        PowerSeries.coeff 1 e.toPowerSeries * c := by
      congr 1
      rw [finsum_eq_single _ 1]
      · simp [deltaTerm, smul_eq_mul]
      · intro n hn
        simp [deltaTerm, hn]
    _ = (∑ᶠ n : ℕ, oldTerm n) + π * c := by
      rw [LubinTateSeries.coeff_one_eq_uniformizer]

private theorem coeff_defect_add_monomial
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff d
        (defect e ebar (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff d (defect e ebar H) +
        π * ((1 - π ^ (d.degree - 1)) * c) := by
  have hdegree : d.degree = (d.degree - 1) + 1 := by
    omega
  have hpow :
      π ^ d.degree = π * π ^ (d.degree - 1) := by
    calc
      π ^ d.degree = π ^ ((d.degree - 1) + 1) :=
        congrArg (fun n : ℕ => π ^ n) hdegree
      _ = π ^ (d.degree - 1) * π := by
        rw [pow_succ]
      _ = π * π ^ (d.degree - 1) := by
        rw [mul_comm]
  simp only [
    defect,
    map_sub,
    coeff_subst_lubinTateSeries_add_monomial e hH d hd c,
    coeff_subst_inVariables_add_monomial ebar H d c,
    hpow]
  ring

theorem correctedIntertwiner_hasLinearTerm
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    HasLinearTerm (correctedIntertwiner hπ e ebar hH d hd) L := by
  rw [correctedIntertwiner, HasLinearTerm]
  have hd' : (2 : ℕ∞) ≤ (d.degree : ℕ∞) := by
    exact_mod_cast hd
  have hcorrection :
      (2 : ℕ∞) ≤ (monomialCorrection hπ e ebar hH d hd).order :=
    hd'.trans
      (degree_le_order_monomial d
        (correctionCoefficient hπ e ebar hH d hd))
  rw [show
    H + monomialCorrection hπ e ebar hH d hd - linearForm L =
      (H - linearForm L) +
        monomialCorrection hπ e ebar hH d hd by ring]
  exact
    (le_min hH hcorrection).trans
      MvPowerSeries.min_order_le_add

theorem coeff_defect_correctedIntertwiner_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    MvPowerSeries.coeff d
        (defect e ebar
          (correctedIntertwiner hπ e ebar hH d hd)) = 0 := by
  rw [
    correctedIntertwiner,
    monomialCorrection,
    coeff_defect_add_monomial e ebar hH d hd,
    ← uniformizer_mul_normalizedDefectCoefficient hπ e ebar hH d,
    correctionCoefficient_spec hπ e ebar hH d hd]
  ring

end SameUniformizer
end LubinTate

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

open scoped Pointwise
open Algebra Module

noncomputable local instance instanceBasic1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

abbrev decompositionGroup
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Subgroup G :=
  MulAction.stabilizer G P

@[simp]
theorem mem_decompositionGroup_iff
    {P : Ideal B} {G : Type*} [Group G] [MulSemiringAction G B] {σ : G} :
    σ ∈ decompositionGroup P G ↔ σ • P = P :=
  Iff.rfl

abbrev inertiaGroup
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Subgroup G :=
  P.toAddSubgroup.inertia G

@[simp]
theorem mem_inertiaGroup_iff
    {P : Ideal B} {G : Type*} [Group G] [MulSemiringAction G B] {σ : G} :
    σ ∈ inertiaGroup P G ↔ ∀ x : B, σ • x - x ∈ P :=
  Iff.rfl

abbrev residueStabilizerHom
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    decompositionGroup P G →* (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  Ideal.Quotient.stabilizerHom P p G

@[simp] theorem residueStabilizerHom_apply
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (σ : decompositionGroup P G) (b : B) :
    residueStabilizerHom p P G σ b = ↑(σ • b) :=
  Ideal.Quotient.stabilizerHom_apply P p G σ b

instance inertiaSubgroupOfDecomposition_normal
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).Normal := by
  refine ⟨?_⟩
  intro σ hσ τ
  rw [Subgroup.mem_subgroupOf] at hσ ⊢
  rw [mem_inertiaGroup_iff] at hσ ⊢
  intro x
  let y : B := (σ : G) • ((τ : G)⁻¹ • x) - ((τ : G)⁻¹ • x)
  have hy : y ∈ P := hσ ((τ : G)⁻¹ • x)
  have hτy : (τ : G) • y ∈ (τ : G) • P :=
    Ideal.smul_mem_pointwise_smul (τ : G) y P hy
  rw [τ.property] at hτy
  simpa [y, smul_sub, mul_smul, inv_smul_smul] using hτy

theorem exists_smul_eq_of_isGaloisGroup
    (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    ∃ σ : G, σ • P = Q := by
  exact Ideal.exists_smul_eq_of_isGaloisGroup p P Q G

theorem dedekindRamification_ramificationIdx_eq
    (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    P.ramificationIdx A = Q.ramificationIdx A := by
  exact Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q G

theorem dedekindRamification_inertiaDeg_eq
    (p : Ideal A) [p.IsMaximal] (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    P.inertiaDeg A = Q.inertiaDeg A := by
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup p P Q G

noncomputable def dedekindDecomposition_primesOverEquivQuotientDecompositionGroup
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    p.primesOver B ≃ G ⧸ decompositionGroup P G :=
  (Set.equivOfEq
      (IsInvariant.orbit_eq_primesOver A B G p P).symm).trans
    (MulAction.orbitEquivQuotientStabilizer G P)

theorem dedekindDecomposition_ncard_primesOver_eq_decomposition_index
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard = (decompositionGroup P G).index := by
  rw [← IsInvariant.orbit_eq_primesOver A B G p P]
  exact (MulAction.index_stabilizer G P).symm

theorem dedekindDecomposition_decompositionGroup_eq_top_iff_primesOver_ncard_eq_one
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    decompositionGroup P G = ⊤ ↔ (p.primesOver B).ncard = 1 := by
  rw [dedekindDecomposition_ncard_primesOver_eq_decomposition_index (A := A) (B := B) p P G]
  exact Iff.symm Subgroup.index_eq_one

theorem dedekindDecomposition_decompositionGroup_eq_bot_iff_primesOver_ncard_eq_card
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    decompositionGroup P G = ⊥ ↔ (p.primesOver B).ncard = Nat.card G := by
  constructor
  · intro hG
    rw [dedekindDecomposition_ncard_primesOver_eq_decomposition_index
      (A := A) (B := B) p P G, hG, Subgroup.index_bot]
  · intro hp
    have hindex : (decompositionGroup P G).index = Nat.card G := by
      rw [← dedekindDecomposition_ncard_primesOver_eq_decomposition_index
        (A := A) (B := B) p P G, hp]
    apply Subgroup.eq_bot_of_card_eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G))
      (by simpa [hindex] using (decompositionGroup P G).index_mul_card)

theorem dedekindRamification_residueAction_ker
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    MonoidHom.ker (residueStabilizerHom p P G) =
      (inertiaGroup P G).subgroupOf (decompositionGroup P G) := by
  exact Ideal.Quotient.ker_stabilizerHom P p G

theorem dedekindRamification_residueAction_mulExact
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    Function.MulExact
      ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype
      (residueStabilizerHom p P G) := by
  rw [MonoidHom.mulExact_iff, dedekindRamification_residueAction_ker]
  exact (Subgroup.range_subtype _).symm

theorem dedekindRamification_residueAction_surjective
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Function.Surjective (residueStabilizerHom p P G) := by
  exact Ideal.Quotient.stabilizerHom_surjective G p P

theorem dedekindRamification_residueExtension_normal
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G] :
    Normal (A ⧸ p) (B ⧸ P) := by
  exact Ideal.Quotient.normal (A := A) G p P

theorem dedekindRamification_residueExtension_isGalois
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G] [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] :
    IsGalois (A ⧸ p) (B ⧸ P) := by
  exact isGalois_iff.mpr
    ⟨inferInstance, dedekindRamification_residueExtension_normal (A := A) (B := B) p P G⟩

theorem dedekindResidue_residueExtension_normal_and_residueAction_surjective
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Normal (A ⧸ p) (B ⧸ P) ∧
      Function.Surjective (residueStabilizerHom p P G) := by
  exact
    ⟨dedekindRamification_residueExtension_normal (A := A) (B := B) p P G,
      dedekindRamification_residueAction_surjective (A := A) (B := B) p P G⟩

theorem dedekindRamification_residueAction_shortExact
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Function.Injective
        ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype ∧
      Function.MulExact
        ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype
        (residueStabilizerHom p P G) ∧
      Function.Surjective (residueStabilizerHom p P G) := by
  exact
    ⟨Subtype.coe_injective, dedekindRamification_residueAction_mulExact p P G,
      dedekindRamification_residueAction_surjective p P G⟩

def dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    decompositionGroup P G ⧸
        (inertiaGroup P G).subgroupOf (decompositionGroup P G) ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  (QuotientGroup.quotientMulEquivOfEq
      (dedekindRamification_residueAction_ker p P G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (residueStabilizerHom p P G)
      (dedekindRamification_residueAction_surjective p P G))

theorem dedekindRamification_residueAction_injective_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (hI : inertiaGroup P G = ⊥) :
    Function.Injective (residueStabilizerHom p P G) :=
  (MonoidHom.ker_eq_bot_iff (residueStabilizerHom p P G)).mp <| by
    rw [dedekindRamification_residueAction_ker, hI, Subgroup.bot_subgroupOf]

theorem dedekindRamification_residueAction_bijective_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    Function.Bijective (residueStabilizerHom p P G) :=
  ⟨dedekindRamification_residueAction_injective_of_inertiaGroup_eq_bot p P G hI,
    dedekindRamification_residueAction_surjective p P G⟩

noncomputable def dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    decompositionGroup P G ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  MulEquiv.ofBijective (residueStabilizerHom p P G)
    (dedekindRamification_residueAction_bijective_of_inertiaGroup_eq_bot p P G hI)

noncomputable def dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    ((B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) →* G :=
  (decompositionGroup P G).subtype.comp
    (dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
      p P G hI).symm.toMonoidHom

theorem dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot_injective
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    Function.Injective
      (dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot p P G hI) := by
  intro σ τ hστ
  apply (dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
    p P G hI).symm.injective
  exact Subtype.ext <| by
    simpa [dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot] using hστ

theorem dedekindRamification_galois_prime_decomposition
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Ideal.map (algebraMap A B) p =
      ∏ P ∈ p.primesOver B, P ^ Ideal.ramificationIdxIn p B := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := B) (S := A) (p := p) hp]
  apply Finset.prod_congr rfl
  intro P hP
  have hP' : P ∈ p.primesOver B := by
    simpa [Set.mem_toFinset] using hP
  have : P.IsPrime := hP'.1
  have : P.LiesOver p := hP'.2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G]

theorem dedekindRamification_galois_fundamental_identity
    [IsDedekindDomain A] (p : Ideal A) [p.IsMaximal] (_hpb : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard *
        (Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B) =
      Nat.card G := by
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G

theorem dedekindRamification_unramified_decomposition_law
    [IsDedekindDomain A]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hunramified : Ideal.ramificationIdxIn p B = 1) :
    (p.primesOver B).ncard * Ideal.inertiaDegIn p B =
      Nat.card G := by
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  simpa [hunramified] using hfund

theorem
    dedekindRamification_unramified_numberOfPrimes_eq_degree_div_inertiaDegree
    [IsDedekindDomain A]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hunramified : Ideal.ramificationIdxIn p B = 1) :
    (p.primesOver B).ncard =
      Nat.card G / Ideal.inertiaDegIn p B := by
  have h :=
    dedekindRamification_unramified_decomposition_law
      (A := A) p hp B G hunramified
  rw [← h]
  symm
  simpa [Nat.mul_comm] using
    (Nat.mul_div_cancel_left
      (p.primesOver B).ncard
      (Nat.pos_of_ne_zero
        (Ideal.inertiaDegIn_ne_zero
          (A := A) (B := B) (p := p) G)))

theorem dedekindRamification_ncard_primesOver_mul_decomposition_card
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard * Nat.card (decompositionGroup P G) =
      Nat.card G := by
  rw [← IsInvariant.orbit_eq_primesOver A B G p P]
  simpa [decompositionGroup] using
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)

theorem dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B := by
  have hdec :=
    dedekindRamification_ncard_primesOver_mul_decomposition_card
      (A := A) (B := B) p P G
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  exact
    Nat.mul_left_cancel
      (Nat.pos_of_ne_zero (IsDedekindDomain.primesOver_ncard_ne_zero p B))
      (hdec.trans hfund.symm)

theorem dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
  Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
      P.inertiaDeg A := by
  have h : IsGalois (A ⧸ p) (B ⧸ P) :=
    isGalois_iff.mpr ⟨inferInstance, Ideal.Quotient.normal (A := A) G p P⟩
  let : Module.Finite (A ⧸ p) (B ⧸ P) := Ideal.Quotient.finite_of_isInvariant G p P
  let : FiniteDimensional (A ⧸ p) (B ⧸ P) := IsGalois.finiteDimensional_of_finite
    (F := A ⧸ p) (E := B ⧸ P)
  calc
    Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) := by
      exact
        Nat.card_congr
          (dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
            (A := A) (B := B) p P G).toEquiv
    _ = Module.finrank (A ⧸ p) (B ⧸ P) := by
      simpa using (IsGalois.card_aut_eq_finrank (F := A ⧸ p) (E := B ⧸ P))
    _ = P.inertiaDeg A := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal p P]

theorem dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDegIn
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
      Ideal.inertiaDegIn p B := by
  rw [dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
    (A := A) (B := B) p P G]
  exact (Ideal.inertiaDegIn_eq_inertiaDeg p P G).symm

theorem dedekindRamification_decomposition_card_eq_quotient_card_mul_inertia_card
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Nat.card (decompositionGroup P G) =
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) *
        Nat.card (inertiaGroup P G) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G))]
  congr 1
  exact
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe
        (Ideal.inertia_le_stabilizer (M := G) P)).toEquiv

theorem dedekindRamification_decomposition_card_eq_inertia_card_mul_inertiaDegIn
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      Nat.card (inertiaGroup P G) * Ideal.inertiaDegIn p B := by
  rw [dedekindRamification_decomposition_card_eq_quotient_card_mul_inertia_card
    (B := B) P G,
    dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDegIn
      (A := A) (B := B) p P G,
    mul_comm]

theorem dedekindRamification_inertia_card_eq_ramificationIdxIn
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) (P : Ideal B) [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (P.toAddSubgroup.inertia G) = Ideal.ramificationIdxIn p B := by
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let : p.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver P p
  have hdecomp_inertia :=
    dedekindRamification_decomposition_card_eq_inertia_card_mul_inertiaDegIn
      (A := A) (B := B) p P G
  have hdecomp_ramification :=
    dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
      (A := A) (B := B) p hp P G
  have hinertiaDeg_pos : 0 < Ideal.inertiaDegIn p B := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p P G]
    exact P.inertiaDeg_pos A
  apply Nat.mul_left_cancel hinertiaDeg_pos
  calc
    Ideal.inertiaDegIn p B * Nat.card (P.toAddSubgroup.inertia G) =
        Nat.card (P.toAddSubgroup.inertia G) * Ideal.inertiaDegIn p B := by
      rw [mul_comm]
    _ = Nat.card (decompositionGroup P G) := hdecomp_inertia.symm
    _ = Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B :=
      hdecomp_ramification
    _ = Ideal.inertiaDegIn p B * Ideal.ramificationIdxIn p B := by
      rw [mul_comm]

end Dedekind
end HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Polynomial
section
namespace RamificationTheory.HilbertRamification
namespace Higher

theorem polynomial_eval₂_sub_mem_of_sub_mem
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal S) {x y : S} (hxy : x - y ∈ I)
    (P : Polynomial R) :
    P.eval₂ f x - P.eval₂ f y ∈ I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add]
      have hsum : (P.eval₂ f x - P.eval₂ f y) +
          (Q.eval₂ f x - Q.eval₂ f y) ∈ I :=
        Ideal.add_mem I hP hQ
      convert hsum using 1
      ring
  | monomial n a =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
      have hpow : x ^ n - y ^ n ∈ I := by
        rcases sub_dvd_pow_sub_pow x y n with ⟨c, hc⟩
        rw [hc]
        exact Ideal.mul_mem_right c I hxy
      have hrewrite : f a * x ^ n - f a * y ^ n =
          f a * (x ^ n - y ^ n) := by
        ring
      rw [hrewrite]
      exact Ideal.mul_mem_left I (f a) hpow

end Higher
end RamificationTheory.HilbertRamification
end

