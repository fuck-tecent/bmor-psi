import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book102GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book103GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book104GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book105Classical
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormConductor
section
open scoped NumberField Classical IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain Topology

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance normConductorIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

omit [NumberField L] in

theorem exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ,
      RayClass.localHigherUnitGroup v n ≤
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  have hnormOne :
      (1 : (v.adicCompletion K)ˣ) ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :=
    (chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v).one_mem
  have hnormNhds :
      (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :
        Set (v.adicCompletion K)ˣ) ∈
        𝓝 (1 : (v.adicCompletion K)ˣ) :=
    (chosenFinitePlaceLocalNormSubgroup_isOpen
      (K := K) (L := L) v).mem_nhds hnormOne
  obtain ⟨n, hn⟩ :=
    RayClass.exists_localHigherUnitGroup_subset v hnormNhds
  exact ⟨n, fun _ hx => hn hx⟩

noncomputable def ideleClassNormLocalHigherUnitExponent
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.find
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)

omit [NumberField L] in

theorem ideleClassNormLocalHigherUnitExponent_spec
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v) ≤
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v :=
  Nat.find_spec
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)

omit [NumberField L] in

theorem ideleClassNormLocalHigherUnitExponent_min
    (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ}
    (hn :
      RayClass.localHigherUnitGroup v n ≤
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v ≤ n :=
  Nat.find_min'
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
    hn

omit [NumberField L] in

theorem ideleClassNormLocalHigherUnitExponent_eq_zero_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 ↔
      (v.adicCompletionIntegers K).units ≤
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  constructor
  · intro hzero
    simpa only [hzero, RayClass.localHigherUnitGroup_zero] using
      ideleClassNormLocalHigherUnitExponent_spec
        (K := K) (L := L) v
  · intro hunits
    apply Nat.eq_zero_of_le_zero
    apply
      ideleClassNormLocalHigherUnitExponent_min
        (K := K) (L := L) v
    simpa only [RayClass.localHigherUnitGroup_zero] using hunits

omit [NumberField L] in

theorem ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
  rw [RayClass.localHigherUnitGroup_zero]
  exact
    adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram

theorem ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ ramifiedBaseFinitePlaces
        (K := K) (L := L)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 := by
  apply
    ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
      (K := K) (L := L) v
  apply
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  by_contra hram
  apply hv
  rw [mem_ramifiedBaseFinitePlaces_iff]
  exact
    ⟨finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      finitePlaceExtensionCentre_liesOver
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      hram⟩

noncomputable def ideleClassNormDefiningModulus :
    RayClass.FiniteModulus K :=
  Finsupp.onFinset
    (ramifiedBaseFinitePlaces (K := K) (L := L))
    (ideleClassNormLocalHigherUnitExponent (K := K) (L := L))
    (by
      intro v hv
      by_contra hvRamified
      exact
        hv
          (ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
            (K := K) (L := L) v hvRamified))

@[simp]
theorem ideleClassNormDefiningModulus_apply
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormDefiningModulus (K := K) (L := L) v =
      ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v :=
  Finsupp.onFinset_apply

theorem ideleClassNormDefiningModulus_local_spec
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormDefiningModulus (K := K) (L := L) v) ≤
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [ideleClassNormDefiningModulus_apply]
  exact
    ideleClassNormLocalHigherUnitExponent_spec
      (K := K) (L := L) v

theorem ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
    (m : RayClass.FiniteModulus K)
    (hm :
      ∀ v : HeightOneSpectrum (𝓞 K),
        RayClass.localHigherUnitGroup v (m v) ≤
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v) :
    ideleClassNormDefiningModulus (K := K) (L := L) ≤ m := by
  intro v
  rw [ideleClassNormDefiningModulus_apply]
  exact
    ideleClassNormLocalHigherUnitExponent_min
      (K := K) (L := L) v (hm v)

theorem mem_ideleClassNormDefiningModulus_support_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈
        (ideleClassNormDefiningModulus
          (K := K) (L := L)).support ↔
      ¬ (v.adicCompletionIntegers K).units ≤
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  rw [Finsupp.mem_support_iff,
    ideleClassNormDefiningModulus_apply]
  exact
    not_congr
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff
        (K := K) (L := L) v)

theorem ideleClassNormDefiningModulus_support_subset_ramifiedBaseFinitePlaces :
    (ideleClassNormDefiningModulus
        (K := K) (L := L)).support ⊆
      ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  intro v hv
  by_contra hvRamified
  have hne :
      ideleClassNormDefiningModulus
          (K := K) (L := L) v ≠ 0 :=
    Finsupp.mem_support_iff.mp hv
  rw [ideleClassNormDefiningModulus_apply,
    ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
      (K := K) (L := L) v hvRamified] at hne
  exact hne rfl

theorem
    ideleCongruenceSubgroup_normDefiningModulus_le_relativeIdeleNorm_range :
    (RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus
          (K := K) (L := L))).ideleCongruenceSubgroup ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at ha
  refine
    (mem_relativeIdeleNorm_range_iff_localTensorNorms
      (K := K) (L := L) a).2 ⟨?_, ?_⟩
  · intro w
    apply
      infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) w
    have hw :=
      (RayClass.mem_narrowInfiniteCongruenceSubgroup_iff a.1).1 ha.1 w
    simpa only [IdeleGroup.infiniteComponent_apply] using hw
  · intro v
    rw [
      finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    apply
      ideleClassNormDefiningModulus_local_spec
        (K := K) (L := L) v
    have hv :=
      (RayClass.mem_finiteCongruenceSubgroup_iff
        (ideleClassNormDefiningModulus (K := K) (L := L)) a.2).1
          ha.2 v
    simpa only [IdeleGroup.finiteComponent_apply] using hv

theorem ideleClassNormDefiningModulus_isDefiningModulus :
    IsDefiningModulus
      ((OrdinaryIdeleClass.normToBase K L).range)
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus (K := K) (L := L))) := by
  rw [IsDefiningModulus, RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (OrdinaryIdeleClass.normToBase K L).range
    obtain ⟨z, hz⟩ :=
      ideleCongruenceSubgroup_normDefiningModulus_le_relativeIdeleNorm_range
        (K := K) (L := L) ha
    refine
      ⟨QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L)
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z), ?_⟩
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.norm K L
            (relativeIdeleBaseChangeMulEquiv
              (K := K) (L := L) z)) =
        QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a
    rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]
  · intro a ha
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (OrdinaryIdeleClass.normToBase K L).range
    have haOne :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha
    rw [haOne]
    exact ((OrdinaryIdeleClass.normToBase K L).range).one_mem

noncomputable def ideleClassNormConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨(OrdinaryIdeleClass.normToBase K L).range,
    ⟨RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus (K := K) (L := L)),
      ideleClassNormDefiningModulus_isDefiningModulus
        (K := K) (L := L)⟩⟩

noncomputable def ideleClassNormNarrowFiniteConductor :
    RayClass.FiniteModulus K :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor

theorem ideleClassNorm_range_isOpen :
    IsOpen
      (((OrdinaryIdeleClass.normToBase K L).range :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) := by
  exact
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).isOpen

theorem ideleClassNorm_range_isClosed :
    IsClosed
      (((OrdinaryIdeleClass.normToBase K L).range :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).isClosed

instance ideleClassNorm_rangeFiniteIndex :
    ((OrdinaryIdeleClass.normToBase K L).range).FiniteIndex :=
  ConductorialSubgroup.finiteIndex
    (ideleClassNormConductorialSubgroup (K := K) (L := L))

theorem ideleClassNorm_narrowFiniteConductor_isDefiningModulus :
    IsDefiningModulus
      ((OrdinaryIdeleClass.normToBase K L).range)
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor_isDefiningModulus

noncomputable def
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) →*
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))))
    ((OrdinaryIdeleClass.normToBase K L).range)
    (MonoidHom.id _)
    (fun _ hx =>
      ideleClassNorm_narrowFiniteConductor_isDefiningModulus
        (K := K) (L := L) hx)

@[simp]
theorem narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_mk
    (x : IdeleClassGroup K) :
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L)
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) x) =
      QuotientGroup.mk'
        ((OrdinaryIdeleClass.normToBase K L).range) x :=
  rfl

theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective :
    Function.Surjective
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L)) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((OrdinaryIdeleClass.normToBase K L).range) q
  exact
    ⟨QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) x,
      rfl⟩

theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker :
    MonoidHom.ker
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)) =
      Subgroup.map
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))))
        ((OrdinaryIdeleClass.normToBase K L).range) := by
  unfold narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
  let N :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
  let M := (OrdinaryIdeleClass.normToBase K L).range
  change
    (QuotientGroup.map N M (MonoidHom.id (IdeleClassGroup K)) _).ker =
      Subgroup.map (QuotientGroup.mk' N) M
  simpa only [Subgroup.comap_id] using
    (QuotientGroup.ker_map (N := N) M
      (MonoidHom.id (IdeleClassGroup K))
      (show N ≤ Subgroup.comap (MonoidHom.id (IdeleClassGroup K)) M from
        fun _ hx =>
          ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L) hx))

noncomputable def
    narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient :
    (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L))) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor
                  (K := K) (L := L)))))
          ((OrdinaryIdeleClass.normToBase K L).range)) ≃*
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker
        (K := K) (L := L)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L))
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
        (K := K) (L := L)))

theorem
    narrowFiniteConductorRayClassGroup_card_eq_normSubgroupImage_card_mul_normQuotient_card :
    Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite
                  (ideleClassNormNarrowFiniteConductor
                    (K := K) (L := L)))))
            ((OrdinaryIdeleClass.normToBase K L).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) := by
  let f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L)
  have hf : Function.Surjective f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L)
  calc
    Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ = Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite
                  (ideleClassNormNarrowFiniteConductor
                    (K := K) (L := L)))))
            ((OrdinaryIdeleClass.normToBase K L).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) := by
      rw [
        narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker
          (K := K) (L := L)]

theorem
    ideleClassNormQuotient_card_dvd_narrowFiniteConductorRayClassGroup_card :
    Nat.card
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ∣
      Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le
      (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
        (K := K) (L := L))

theorem ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) ≤
      ideleClassNormDefiningModulus (K := K) (L := L) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor_le
    (ideleClassNormDefiningModulus_isDefiningModulus
      (K := K) (L := L))

theorem ideleClassNorm_narrowFiniteConductor_apply_le_localHigherUnitExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v ≤
      ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v := by
  have hle :=
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_le
      (ideleClassNormDefiningModulus_isDefiningModulus
        (K := K) (L := L))
  simpa only [ideleClassNormNarrowFiniteConductor,
    RayClass.Modulus.finitePart_narrowOfFinite,
    ideleClassNormDefiningModulus_apply] using hle v

theorem
    ideleClassNorm_narrowFiniteConductor_support_subset_normDefiningModulus_support :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support ⊆
      (ideleClassNormDefiningModulus
        (K := K) (L := L)).support := by
  intro v hv
  have hfinite_ne :
      ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v ≠ 0 :=
    Finsupp.mem_support_iff.mp hv
  apply Finsupp.mem_support_iff.mpr
  intro hlocal_zero
  apply hfinite_ne
  exact Nat.eq_zero_of_le_zero
    ((ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
      (K := K) (L := L) v).trans_eq hlocal_zero)

theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
    (v : HeightOneSpectrum (𝓞 K))
    (hlocal :
      RayClass.localHigherUnitClassSubgroup v 0 ≤
        (OrdinaryIdeleClass.normToBase K L).range) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  change v ∉
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor.support
  rw [Finsupp.notMem_support_iff,
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v]
  exact
    Nat.eq_zero_of_le_zero
      ((ideleClassNormConductorialSubgroup
        (K := K) (L := L)).narrowFiniteLocalConductorExponent_le v hlocal)

theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  apply
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
      (K := K) (L := L) v
  exact
    localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_isUnramifiedAt
      (K := K) (L := L) v hunram

theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_splitsCompletely
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  apply
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
      (K := K) (L := L) v
  intro c hc
  obtain ⟨x, hx, rfl⟩ := hc
  apply
    finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely
      (K := K) (L := L) v hsplit
  exact ⟨x, rfl⟩

theorem ideleClassNorm_narrowFiniteConductor_support_subset_ramifiedBaseFinitePlaces :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support ⊆
      ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  intro v hv
  by_contra hvRamified
  have hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
    by_contra hram
    apply hvRamified
    rw [mem_ramifiedBaseFinitePlaces_iff]
    exact
      ⟨finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v),
        finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v),
        hram⟩
  exact
    (not_mem_ideleClassNorm_narrowFiniteConductor_support_of_isUnramifiedAt
      (K := K) (L := L) v hunram) hv

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassNormTopology
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory

private noncomputable abbrev normTopologyIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance instanceIdeleClassNormTopology1NormTopologyIdeleClassCommGroup :
    CatalanProofSupport.instanceType (@normTopologyIdeleClassCommGroup) := @normTopologyIdeleClassCommGroup


noncomputable def rationalTransportedNormSubgroup
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K)) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : NumberField F := NumberField.of_module_finite ℚ F
    AddSubgroup (Additive (IdeleClassGroup F)) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : NumberField F := NumberField.of_module_finite ℚ F
  exact
    H.map
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        K).symm.toAddMonoidHom

private theorem rationalNormOpenSubgroup_exists_finiteNormSubgroup
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K))
    (hH : IsNormOpen rationalIdeleClassRepresentation K
      (H : Set
        (KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K))) :
    ∃ L : FiniteGaloisSubextension K,
      FiniteGaloisSubextension.normSubgroup
        rationalIdeleClassRepresentation L ≤ H := by
  exact
    (normTopology_addSubgroup_isOpen_iff
      rationalIdeleClassRepresentation K H).1 hH

private theorem isOpen_addSubgroup_of_eq
    {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H H' : AddSubgroup A) (h : H = H')
    (hopen : IsOpen (H' : Set A)) :
    IsOpen (H : Set A) := by
  exact h.symm ▸ hopen

private theorem
    rationalFiniteNormSubgroup_map_eq_ordinaryIdeleClassNormRange
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (L : FiniteGaloisSubextension K) :
    letI : Finite
        (K.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K L.field L.below) :=
      L.finite
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E :=
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    letI :
        (CyclicCohomology.extensionSubgroup
          K L.field L.below).Normal :=
      L.normal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L.field L.below L.normal
    (finiteNormSubgroup rationalIdeleClassRepresentation
        K L.field L.below).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          K).symm.toAddMonoidHom =
      (OrdinaryIdeleClass.normToBase F E).range.toAddSubgroup := by
  exact
    map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      (hKfinite := hKfinite) (hfinite := L.finite)
      K L.field L.below L.normal

private theorem rationalOrdinaryIdeleClassNormRange_isOpen
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (L : FiniteGaloisSubextension K) :
    letI : Finite
        (K.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K L.field L.below) :=
      L.finite
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E :=
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    letI :
        (CyclicCohomology.extensionSubgroup
          K L.field L.below).Normal :=
      L.normal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L.field L.below L.normal
    IsOpen
      (((OrdinaryIdeleClass.normToBase F E).range.toAddSubgroup :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  intro F E
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    exact NumberField.of_module_finite ℚ F
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
  let : NumberField E := NumberField.of_module_finite F E
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L.field L.below L.normal
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := F) (L := E)

theorem rationalNormOpenSubgroup_isOpen
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K))
    (hH : IsNormOpen rationalIdeleClassRepresentation K
      (H : Set
        (KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K))) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : NumberField F := NumberField.of_module_finite ℚ F
    IsOpen
      ((rationalTransportedNormSubgroup
          (hKfinite := hKfinite) K H :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  intro F
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    exact NumberField.of_module_finite ℚ F
  let eK :
      Additive (IdeleClassGroup F) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K
  rcases
      rationalNormOpenSubgroup_exists_finiteNormSubgroup K H hH with
    ⟨L, hLH⟩
  let : Finite
      (K.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K L.field L.below) :=
    L.finite
  let :
      (CyclicCohomology.extensionSubgroup
        K L.field L.below).Normal :=
    L.normal
  change
    IsOpen
      ((H.map eK.symm.toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F)))
  apply AddSubgroup.isOpen_mono (AddSubgroup.map_mono hLH)
  have hnormMap :=
    rationalFiniteNormSubgroup_map_eq_ordinaryIdeleClassNormRange
      (hKfinite := hKfinite) K L
  have hopen :=
    rationalOrdinaryIdeleClassNormRange_isOpen
      (hKfinite := hKfinite) K L
  change
    IsOpen
      (((finiteNormSubgroup rationalIdeleClassRepresentation
          K L.field L.below).map
          eK.symm.toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F)))
  exact
    isOpen_addSubgroup_of_eq _ _ hnormMap hopen

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.OrdinaryNormClassField
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open Reciprocity

private noncomputable abbrev ordinaryNormClassFieldIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance instanceOrdinaryNormClassField1OrdinaryNormClassFieldIdeleClassCommGroup :
    CatalanProofSupport.instanceType (@ordinaryNormClassFieldIdeleClassCommGroup) := @ordinaryNormClassFieldIdeleClassCommGroup


private theorem addSubgroup_map_map_eq_of_comp_eq
    {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (S : AddSubgroup A) (f : A →+ B) (g : B →+ C) (h : A →+ C)
    (hcomp : g.comp f = h) :
    (S.map f).map g = S.map h := by
  rw [AddSubgroup.map_map, hcomp]

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerFixedBaseFiniteDimensionalPackage :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerFixedBaseNumberFieldPackage :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) := by
  let hFiniteDimensional : FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
    numberFieldTowerFixedBaseFiniteDimensionalPackage K L
  exact
    NumberField.of_module_finite ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable local instance
    numberFieldTowerFixedBaseFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  numberFieldTowerFixedBaseFiniteDimensionalPackage K L

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable local instance numberFieldTowerFixedBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  numberFieldTowerFixedBaseNumberFieldPackage K L

private noncomputable def ordinaryNormOpenSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    ClassFormation.FiniteAbelianSubextension.NormOpenAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L) := by
  let f : Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation (numberFieldTowerBaseSubgroup K L) :=
    (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom
  refine ⟨H.toAddSubgroup.map f, ?_⟩
  exact numberFieldTowerTransport_isNormOpen_of_normRange_le K L H hLH

private theorem ordinaryNormOpenSubgroup_val
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    (ordinaryNormOpenSubgroup K L H hLH).1 =
      H.toAddSubgroup.map
        (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom :=
  rfl

section FixedBaseTransport

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerIdeleClassEquivAmbientFixed_symm_apply
    (c : Additive (IdeleClassGroup K)) :
    (rationalAbstractFixedFieldIdeleClassEquivFixed
        (numberFieldTowerBaseSubgroup K L)).symm
      (numberFieldTowerIdeleClassEquivAmbientFixed K L c) =
        MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L)) c := by
  let eFixed :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      (numberFieldTowerBaseSubgroup K L)
  let eBase :=
    MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))
  simpa only [numberFieldTowerIdeleClassEquivAmbientFixed,
    AddEquiv.trans_apply] using
      eFixed.symm_apply_apply (eBase c)

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerIdeleClassEquivAmbientFixed_comp :
    (rationalAbstractFixedFieldIdeleClassEquivFixed
        (numberFieldTowerBaseSubgroup K L)).symm.toAddMonoidHom.comp
      (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom =
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L))) := by
  apply AddMonoidHom.ext
  intro c
  exact
    numberFieldTowerIdeleClassEquivAmbientFixed_symm_apply
      K L (c : Additive (IdeleClassGroup K))

private theorem numberFieldTowerBaseTransport_isOpen_of_normRange_le_core
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    IsOpen
      (((H.toAddSubgroup).map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv
              K L))).toAddMonoidHom :
        AddSubgroup
          (Additive
            (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ)
                (numberFieldTowerBaseSubgroup K L))))) :
        Set
          (Additive
            (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ)
                (numberFieldTowerBaseSubgroup K L))))) := by
  let B := numberFieldTowerBaseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) B
  let eFixed :
      Additive (IdeleClassGroup F) ≃+
        KummerTheory.ambientFixedAddSubgroup rationalIdeleClassRepresentation B :=
    rationalAbstractFixedFieldIdeleClassEquivFixed B
  let eBase : Additive (IdeleClassGroup K) ≃+ Additive (IdeleClassGroup F) :=
    MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))
  let eTower :
      Additive (IdeleClassGroup K) ≃+
        KummerTheory.ambientFixedAddSubgroup rationalIdeleClassRepresentation B :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  let N : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation B) :=
    (ordinaryNormOpenSubgroup K L H hLH).1
  have hN :
      IsNormOpen rationalIdeleClassRepresentation B N :=
    (ordinaryNormOpenSubgroup K L H hLH).2
  have hopen :=
    rationalNormOpenSubgroup_isOpen B N hN
  have hcomp :
      eFixed.symm.toAddMonoidHom.comp
          eTower.toAddMonoidHom =
        eBase.toAddMonoidHom :=
    numberFieldTowerIdeleClassEquivAmbientFixed_comp K L
  have hmap :
      rationalTransportedNormSubgroup B N =
        H.toAddSubgroup.map eBase.toAddMonoidHom := by
    simpa only [rationalTransportedNormSubgroup, N,
      ordinaryNormOpenSubgroup_val, AddSubgroup.map_map] using
      congrArg
        (fun f : Additive (IdeleClassGroup K) →+
            Additive (IdeleClassGroup F) =>
          AddSubgroup.map (N := Additive (IdeleClassGroup F)) f H.toAddSubgroup)
        hcomp
  exact
    (congrArg
      (fun S : AddSubgroup (Additive (IdeleClassGroup F)) =>
        IsOpen (S : Set (Additive (IdeleClassGroup F))))
      hmap).mp hopen

end FixedBaseTransport

theorem exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    ∃ M : FiniteAbelianSubextension
        (numberFieldTowerBaseSubgroup K L),
      M.normSubgroup rationalIdeleClassRepresentation =
        (H.toAddSubgroup).map
          (numberFieldTowerIdeleClassEquivAmbientFixed
            K L).toAddMonoidHom := by
  let :=
    numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L
  let B : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    { field := numberFieldTowerBaseSubgroup K L
      finite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L }
  let N := ordinaryNormOpenSubgroup K L H hLH
  obtain ⟨M, hM⟩ :
      ∃ M : FiniteAbelianSubextension
          (numberFieldTowerBaseSubgroup K L),
        FiniteAbelianSubextension.normSubgroupMap
            rationalIdeleClassRepresentation M = N :=
    FiniteAbelianSubextension.normSubgroupMap_surjective
      Reciprocity.rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom B N
  refine ⟨M, ?_⟩
  rw [← FiniteAbelianSubextension.normSubgroupMap_val]
  rw [congrArg Subtype.val hM]
  exact ordinaryNormOpenSubgroup_val K L H hLH

theorem numberFieldTowerBaseTransport_isOpen_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    let B := numberFieldTowerBaseSubgroup K L
    let F := abstractFixedField ℚ (SeparableClosure ℚ) B
    IsOpen
      (((H.toAddSubgroup).map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv
              K L))).toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  exact
    numberFieldTowerBaseTransport_isOpen_of_normRange_le_core
      K L H hLH

noncomputable def ordinaryNormClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    FiniteAbelianSubextension (numberFieldTowerBaseSubgroup K L) :=
  Classical.choose
    (exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
      K L H hLH)

theorem ordinaryNormClassFieldSubextension_normSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    (ordinaryNormClassFieldSubextension K L H hLH).normSubgroup
        rationalIdeleClassRepresentation =
      H.toAddSubgroup.map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).toAddMonoidHom :=
  Classical.choose_spec
    (exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
      K L H hLH)

noncomputable abbrev ordinaryNormClassFieldBase : Type :=
  abstractFixedField ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable instance ordinaryNormClassFieldBaseFiniteDimensional :
    FiniteDimensional ℚ (ordinaryNormClassFieldBase K L) :=
  numberFieldTowerFixedBaseFiniteDimensionalPackage K L

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable instance ordinaryNormClassFieldBaseNumberField :
    NumberField (ordinaryNormClassFieldBase K L) :=
  numberFieldTowerFixedBaseNumberFieldPackage K L

noncomputable abbrev ordinaryNormClassFieldExtension
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ)
    (ordinaryNormClassFieldSubextension K L H hLH).below

noncomputable instance ordinaryNormClassFieldExtensionFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    FiniteDimensional (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (ordinaryNormClassFieldSubextension K L H hLH).field
    (ordinaryNormClassFieldSubextension K L H hLH).below
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
    (ordinaryNormClassFieldSubextension K L H hLH).finite

noncomputable instance ordinaryNormClassFieldScalarTower
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    IsScalarTower ℚ (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable instance ordinaryNormClassFieldAbsoluteFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    FiniteDimensional ℚ
      (ordinaryNormClassFieldExtension K L H hLH) :=
  FiniteDimensional.trans ℚ (ordinaryNormClassFieldBase K L)
    (ordinaryNormClassFieldExtension K L H hLH)

noncomputable instance ordinaryNormClassFieldExtensionNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    NumberField (ordinaryNormClassFieldExtension K L H hLH) :=
  NumberField.of_module_finite ℚ
    (ordinaryNormClassFieldExtension K L H hLH)

noncomputable instance ordinaryNormClassFieldExtensionIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    IsGalois (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (ordinaryNormClassFieldSubextension K L H hLH).field
    (ordinaryNormClassFieldSubextension K L H hLH).below
    (ordinaryNormClassFieldSubextension K L H hLH).normal

noncomputable instance ordinaryNormClassFieldExtensionIsAbelianGalois
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    IsAbelianGalois (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois
    (ordinaryNormClassFieldSubextension K L H hLH)

noncomputable abbrev ordinaryNormClassFieldBaseEquiv :
    K ≃ₐ[ℚ] ordinaryNormClassFieldBase K L :=
  numberFieldTowerAbstractBaseFieldEquiv K L

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem ordinaryNormClassFieldBaseIdeleClassTransport_comp :
    let B := numberFieldTowerBaseSubgroup K L
    let eFixed := rationalAbstractFixedFieldIdeleClassEquivFixed B
    let eBase :=
      MulEquiv.toAdditive
        (ideleClassCongr (ordinaryNormClassFieldBaseEquiv K L))
    let eTower := numberFieldTowerIdeleClassEquivAmbientFixed K L
    eFixed.symm.toAddMonoidHom.comp eTower.toAddMonoidHom =
      eBase.toAddMonoidHom := by
  exact numberFieldTowerIdeleClassEquivAmbientFixed_comp K L

theorem ordinaryNormClassField_ideleClassNorm_range
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    (OrdinaryIdeleClass.normToBase
      (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (ideleClassCongr
              (ordinaryNormClassFieldBaseEquiv K L))).toAddMonoidHom := by
  let M := ordinaryNormClassFieldSubextension K L H hLH
  let B := numberFieldTowerBaseSubgroup K L
  let hRelativeQuotientFinite : Finite
      (B.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup B M.field M.below) :=
    M.finite
  let eFixed := rationalAbstractFixedFieldIdeleClassEquivFixed B
  let eTower := numberFieldTowerIdeleClassEquivAmbientFixed K L
  let f : Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation B :=
    eTower.toAddMonoidHom
  let g : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation B →+
        Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L)) :=
    eFixed.symm.toAddMonoidHom
  let h : Additive (IdeleClassGroup K) →+
      Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L)) :=
    (MulEquiv.toAdditive
      (ideleClassCongr
        (ordinaryNormClassFieldBaseEquiv K L))).toAddMonoidHom
  have hnorm :
      (M.normSubgroup rationalIdeleClassRepresentation).map
          g =
        (OrdinaryIdeleClass.normToBase
          (ordinaryNormClassFieldBase K L)
          (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup := by
    simpa only [FiniteAbelianSubextension.normSubgroup,
      M, B, ordinaryNormClassFieldBase,
      ordinaryNormClassFieldExtension] using
      (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
        B M.field M.below M.normal)
  have hcomp :
      g.comp f = h := by
    simpa only [f, g, h, eFixed, eTower] using
      (ordinaryNormClassFieldBaseIdeleClassTransport_comp K L)
  calc
    (OrdinaryIdeleClass.normToBase
          (ordinaryNormClassFieldBase K L)
          (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup =
        (M.normSubgroup rationalIdeleClassRepresentation).map
          g := hnorm.symm
    _ =
        (H.toAddSubgroup.map f).map g := by
      exact
        congrArg
          (fun S : AddSubgroup
              (KummerTheory.ambientFixedAddSubgroup
                rationalIdeleClassRepresentation B) =>
            AddSubgroup.map
              (N := Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L))) g S)
          (ordinaryNormClassFieldSubextension_normSubgroup
            K L H hLH)
    _ = H.toAddSubgroup.map h := by
      exact
        addSubgroup_map_map_eq_of_comp_eq
          (A := Additive (IdeleClassGroup K))
          (B := KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation B)
          (C := Additive
            (IdeleClassGroup (ordinaryNormClassFieldBase K L)))
          (S := H.toAddSubgroup)
          (f := f) (g := g) (h := h)
          (hcomp := hcomp)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertNormCharacterization
section
open scoped IsMulCommutative NumberField NumberField.LiesOver

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance
    smallHilbertNormCharacterization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

omit [FiniteDimensional K L] in

theorem
    infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
    [IsUnramifiedAtInfinitePlaces K L]
    (v : InfinitePlace K) :
    infiniteTensorNormSubgroup
        (K := K) (L := L) v = ⊤ := by
  obtain ⟨w, hw⟩ :=
    InfinitePlace.comap_surjective
      (K := L) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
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
  rw [
    Algebra.norm_algebraMap,
    InfinitePlace.IsUnramified.finrank_eq_one
      v (w.isUnramified K),
    pow_one]

theorem chosenFinitePlaceIsUnramified_of_no_ramifiedFinitePlaces
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (v : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  apply
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  by_contra hramified
  have hv :
      v ∈ ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
    rw [mem_ramifiedBaseFinitePlaces_iff]
    exact
      ⟨finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v),
        finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v),
        hramified⟩
  rw [hunramifiedFinite] at hv
  simp at hv

theorem
    integralAtFinitePlaces_le_relativeIdeleNorm_range_of_everywhereUnramified
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    IdeleGroup.integralAtFinitePlaces (K := K) ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  refine
    (mem_relativeIdeleNorm_range_iff_localTensorNorms
      (K := K) (L := L) a).2 ⟨?_, ?_⟩
  · intro v
    rw [
      infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
        (K := K) (L := L) v]
    exact Subgroup.mem_top _
  · intro v
    rw [
      finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_no_ramifiedFinitePlaces
          (K := K) (L := L) hunramifiedFinite v)
    change a.2 v ∈ (v.adicCompletionIntegers K).units
    exact
      (FiniteIdeleGroup.mem_integralSubgroup_iff a.2).1 ha v

private theorem integralIdeleClass_mem_ideleClassNorm_range_of_everywhereUnramified
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    {a : IdeleGroup K}
    (ha : a ∈ IdeleGroup.integralAtFinitePlaces (K := K)) :
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  obtain ⟨z, hz⟩ :=
    integralAtFinitePlaces_le_relativeIdeleNorm_range_of_everywhereUnramified
      (K := K) (L := L) hunramifiedFinite ha
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z),
      ?_⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem principalIdeleClass_mem_ideleClassNorm_range
    {a : IdeleGroup K}
    (ha : a ∈ IdeleGroup.principalSubgroup K) :
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  have haOne :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a = 1 :=
    (QuotientGroup.eq_one_iff a).2 ha
  rw [haOne]
  exact ((OrdinaryIdeleClass.normToBase K L).range).one_mem

theorem
    smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    smallHilbertClassFieldNormSubgroup (K := K) ≤
      (OrdinaryIdeleClass.normToBase K L).range := by
  rw [smallHilbertClassFieldNormSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    exact
      integralIdeleClass_mem_ideleClassNorm_range_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite ha
  · intro a ha
    exact
      principalIdeleClass_mem_ideleClassNorm_range
        (K := K) (L := L) ha

def smallHilbertClassFieldQuotientToIdeleClassNormQuotient
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) →*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  QuotientGroup.map
    (smallHilbertClassFieldNormSubgroup (K := K))
    ((OrdinaryIdeleClass.normToBase K L).range)
    (MonoidHom.id _)
    (fun _ hx =>
      smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite hx)

@[simp]
theorem smallHilbertClassFieldQuotientToIdeleClassNormQuotient_mk
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (x : IdeleClassGroup K) :
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) x) =
      QuotientGroup.mk'
        ((OrdinaryIdeleClass.normToBase K L).range) x :=
  rfl

theorem
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((OrdinaryIdeleClass.normToBase K L).range) q
  exact
    ⟨QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := K)) x,
      rfl⟩

theorem
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    MonoidHom.ker
        (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
          (K := K) (L := L) hunramifiedFinite) =
      Subgroup.map
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)))
        ((OrdinaryIdeleClass.normToBase K L).range) := by
  unfold smallHilbertClassFieldQuotientToIdeleClassNormQuotient
  exact
    (QuotientGroup.ker_map
      (N := smallHilbertClassFieldNormSubgroup (K := K))
      ((OrdinaryIdeleClass.normToBase K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx =>
        smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
          (K := K) (L := L) hunramifiedFinite hx)).trans
      (congrArg
        (Subgroup.map
          (QuotientGroup.mk' (smallHilbertClassFieldNormSubgroup (K := K))))
        (Subgroup.comap_id ((OrdinaryIdeleClass.normToBase K L).range)))

def smallHilbertNormImageQuotientEquivIdeleClassNormQuotient
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ((IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup (K := K)))
          ((OrdinaryIdeleClass.normToBase K L).range)) ≃*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
        (K := K) (L := L) hunramifiedFinite).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite)
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
        (K := K) (L := L) hunramifiedFinite))

def classGroupToIdeleClassNormQuotient
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ClassGroup (𝓞 K) →*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
      (K := K) (L := L) hunramifiedFinite).comp
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.toMonoidHom

theorem classGroupToIdeleClassNormQuotient_surjective
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (classGroupToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite) :=
  (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramifiedFinite).comp
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.surjective

theorem
    ideleClassNormQuotient_card_dvd_classNumber_of_everywhereUnramified
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nat.card
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ∣
      NumberField.classNumber K := by
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ∣
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) := by
      simpa only [Subgroup.index_eq_card] using
        Subgroup.index_dvd_of_le
          (smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
            (K := K) (L := L) hunramifiedFinite)
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

theorem
    classNumber_eq_unramifiedNormKernel_card_mul_normQuotient_card
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    NumberField.classNumber K =
      Nat.card
          (MonoidHom.ker
            (classGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramifiedFinite)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) := by
  let f :=
    classGroupToIdeleClassNormQuotient
      (K := K) (L := L) hunramifiedFinite
  have hf : Function.Surjective f :=
    classGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramifiedFinite
  calc
    NumberField.classNumber K =
        Nat.card (ClassGroup (𝓞 K)) := by
      rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    _ =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]

theorem cyclicEverywhereUnramifiedExtensionDegree_dvd_classNumber
    [IsUnramifiedAtInfinitePlaces K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Module.finrank K L ∣
      NumberField.classNumber K := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      ideleClassNormQuotient_card_dvd_classNumber_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite

theorem
    classNumber_eq_unramifiedCyclicNormKernel_card_mul_extensionDegree
    [IsUnramifiedAtInfinitePlaces K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramifiedFinite :
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    NumberField.classNumber K =
      Nat.card
          (MonoidHom.ker
            (classGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramifiedFinite)) *
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      classNumber_eq_unramifiedNormKernel_card_mul_normQuotient_card
        (K := K) (L := L) hunramifiedFinite

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianNormConductor
section
open scoped NumberField Classical NNReal ValuativeRel

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem
    ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 ↔
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  constructor
  · intro hzero
    have hadic :
        (v.adicCompletionIntegers K).units ≤
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v :=
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff
        (K := K) (L := L) v).1 hzero
    let vK := HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    let : SMul K w.1.Completion := hK.toSMul
    let : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let :=
      LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
    let :=
      LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    let : IsAbelianGalois vK.Completion E :=
      LocalClassFieldTheory.localizedCompletion_isAbelianGalois
        vK hvK w
    let : NontriviallyNormedField vK.Completion :=
      absoluteValueExtension_completionNontriviallyNormedField
        vK hvK
    let : LocallyCompactSpace vK.Completion :=
      AbsoluteValue.Completion.locallyCompactSpace
        (finitePlaceCompletionBaseMap_isometry v)
    let : IsUltrametricDist vK.Completion :=
      completionIsUltrametricDist vK hvKna
    let : Valued vK.Completion ℝ≥0 :=
      finitePlaceCompletionValued vK hvKna
    let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
    let : vBase.IsNontrivial :=
      (inferInstance :
        (NormedField.valuation
          (K := vK.Completion)).IsNontrivial)
    let : ValuativeRel vK.Completion :=
      finitePlaceCompletionValuativeRel vK hvKna
    let : vBase.Compatible :=
      Valuation.Compatible.ofValuation vBase
    let : ValuativeRel.IsNontrivial vK.Completion :=
      (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
        inferInstance
    let : IsValuativeTopology vK.Completion :=
      isValuativeTopology_of_valued_ofValuation
        vK.Completion ℝ≥0
    let : IsNonarchimedeanLocalField vK.Completion :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : FiniteDimensional vK.Completion w.1.Completion :=
      AlgebraicNumberTheory.Valuations.completionModuleFinite
        vK hvK w
    let : ContinuousSMul vK.Completion w.1.Completion :=
      continuousSMul_of_algebraMap _ _
        (AbsoluteValue.completionMap_isometry
          vK w.1 w.2).continuous
    let : LocallyCompactSpace w.1.Completion :=
      LocallyCompactSpace.of_finiteDimensional_of_complete
        vK.Completion w.1.Completion
    let eCompletion : E ≃ᵢ w.1.Completion :=
      { toEquiv :=
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK hvK w).toEquiv
        isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
    let : LocallyCompactSpace E :=
      (eCompletion.toHomeomorph.locallyCompactSpace_iff).2
        inferInstance
    let : IsUltrametricDist E :=
      localizedCompletionIsUltrametricDist
        vK w hvKna
    let : Valued E ℝ≥0 :=
      localizedCompletionFinitePlaceValued
        vK w hvKna
    let : ValuativeRel E :=
      localizedCompletionFinitePlaceValuativeRel
        vK w hvKna
    let vExtension : Valuation E ℝ≥0 := Valued.v
    let : vExtension.Compatible :=
      Valuation.Compatible.ofValuation vExtension
    let vExtensionRel := ValuativeRel.valuation E
    let : Valuation.HasExtension
        (ValuativeRel.valuation vK.Completion)
        vExtensionRel :=
      localizedCompletionValuationHasExtension
        vK w hvKna
    let : vExtensionRel.IsNontrivial :=
      Valuation.IsNontrivial.of_hasExtension
        (ValuativeRel.valuation vK.Completion)
        vExtensionRel
    let : ValuativeRel.IsNontrivial E :=
      (ValuativeRel.isNontrivial_iff_isNontrivial
        vExtensionRel).2 inferInstance
    let : IsValuativeTopology E :=
      isValuativeTopology_of_valued_ofValuation E ℝ≥0
    let : IsNonarchimedeanLocalField E :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : Algebra 𝒪[vK.Completion] E :=
      Algebra.ofSubsemiring 𝒪[vK.Completion]
    let :
        IsIntegralClosure 𝒪[E] 𝒪[vK.Completion] E :=
      localizedCompletionIsIntegralClosureWithExtension
        vK w hvK hvKna
    let : Module.Finite 𝒪[vK.Completion] 𝒪[E] :=
      integerRing_moduleFinite_of_isIntegralClosure
        vK.Completion E
    let eField :
        vK.Completion ≃+* v.adicCompletion K :=
      finitePlaceCompletionRingEquiv v
    have hmem (x : vK.Completion) :
        eField x ∈ v.adicCompletionIntegers K ↔
          x ∈ 𝒪[vK.Completion] := by
      simpa [vK, eField] using
        (finitePlaceCompletionRingEquiv_mem_integers_iff
          v x)
    let e :
        vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
      finitePlaceCompletionUnitsContinuousMulEquiv v
    have hfield :
        LocalFieldTheory.fieldPrincipalUnits
            vK.Completion 0 ≤
          LocalFieldTheory.localNormSubgroup
            vK.Completion E := by
      intro x hx
      change
        x ∈
          (LocalFieldTheory.principalUnits
            vK.Completion 0).map
              (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.Completion) at hx
      rcases hx with ⟨u, _hu, rfl⟩
      have hxIntegral :
          LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u ∈
            (𝒪[vK.Completion]).units := by
        rw [Submonoid.mem_units_iff]
        exact ⟨u.1.2, u.2.2⟩
      have heIntegral :
          e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.Completion u) ∈
            (v.adicCompletionIntegers K).units := by
        change
          Units.mapEquiv eField.toMulEquiv
                (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                  vK.Completion u) ∈
            (v.adicCompletionIntegers K).units
        exact
          (unitsMapEquiv_mem_units_iff
            eField.toMulEquiv
            (𝒪[vK.Completion]).toSubmonoid
            (v.adicCompletionIntegers K).toSubmonoid
            hmem
            (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u)).2 hxIntegral
      have heNorm := hadic heIntegral
      change
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u) ∈
          (LocalFieldTheory.localNormSubgroup
            vK.Completion E).map e.toMonoidHom at heNorm
      rcases heNorm with ⟨z, hz, hze⟩
      have hzEq :
          z =
            LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u :=
        e.injective hze
      exact hzEq ▸ hz
    have hlocalConductor :
        LocalClassFieldTheory.localConductorExponent
            vK.Completion E = 0 :=
      (LocalClassFieldTheory.localConductorExponent_eq_zero_iff
        vK.Completion E).2 hfield
    have hunramified :
        IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
          vK.Completion E :=
      (LocalClassFieldTheory.isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
        vK.Completion E).2 hlocalConductor
    simpa [ChosenFinitePlaceIsUnramified] using
      hunramified
  · intro hunramified
    exact
      ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
        (K := K) (L := L) v hunramified

theorem
    mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈
        (ideleClassNormDefiningModulus
          (K := K) (L := L)).support ↔
      ¬ ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  rw [mem_ideleClassNormDefiningModulus_support_iff]
  exact
    not_congr
      ((ideleClassNormLocalHigherUnitExponent_eq_zero_iff
          (K := K) (L := L) v).symm.trans
        (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
          (K := K) (L := L) v))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianLocalConductorComparison
section
open scoped NumberField Classical NNReal ValuativeRel

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K]

theorem finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    letI : Valued vK.Completion ℝ≥0 :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceArtinCompletionValued
        vK hvKna
    letI : ValuativeRel vK.Completion :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
        (finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom =
      RayClass.localHigherUnitGroup v n := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let : Valued vK.Completion ℝ≥0 :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceArtinCompletionValued
      vK hvKna
  let : ValuativeRel vK.Completion :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let eField : vK.Completion ≃+* v.adicCompletion K :=
    finitePlaceCompletionRingEquiv v
  let eIntegers :
      𝒪[vK.Completion] ≃+* v.adicCompletionIntegers K :=
    finitePlaceCompletionIntegerRingEquiv v
  let eIntegralUnits :
      𝒪[vK.Completion]ˣ ≃*
        (v.adicCompletionIntegers K).units :=
    (Units.mapEquiv eIntegers.toMulEquiv).trans
      (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have heField (u : 𝒪[vK.Completion]ˣ) :
      (eIntegralUnits u : (v.adicCompletion K)ˣ) =
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion u) := by
    apply Units.ext
    change
      eField ((u : 𝒪[vK.Completion]) : vK.Completion) =
        eField ((u : 𝒪[vK.Completion]) : vK.Completion)
    rfl
  have hePrincipal (u : 𝒪[vK.Completion]ˣ) :
      RayClass.localHigherUnitMap v n (eIntegralUnits u) = 1 ↔
        u ∈ LocalFieldTheory.principalUnits vK.Completion n := by
    rw [RayClass.localHigherUnitMap_eq_one_iff,
      LocalFieldTheory.mem_principalUnits_iff]
    have hvalue :
        RayClass.localIntegralValue v (eIntegralUnits u) =
          eIntegers (u : 𝒪[vK.Completion]) := by
      change
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
            (eIntegralUnits u) :
          (v.adicCompletionIntegers K)ˣ).1 =
            eIntegers (u : 𝒪[vK.Completion])
      simp [eIntegralUnits]
    rw [hvalue, ← eIntegers.map_one, ← eIntegers.map_sub]
    exact
      ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eIntegers n ((u : 𝒪[vK.Completion]) - 1)
  ext x
  constructor
  · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    apply (RayClass.mem_localHigherUnitGroup_iff v n _).2
    exact ⟨eIntegralUnits u, heField u, (hePrincipal u).2 hu⟩
  · intro hx
    obtain ⟨y, hyx, hy⟩ :=
      (RayClass.mem_localHigherUnitGroup_iff v n x).1 hx
    let u : 𝒪[vK.Completion]ˣ := eIntegralUnits.symm y
    have huy : eIntegralUnits u = y :=
      eIntegralUnits.apply_symm_apply y
    refine
      ⟨LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion u,
        ⟨u, ?_, rfl⟩, ?_⟩
    · apply (hePrincipal u).1
      simpa only [huy] using hy
    · calc
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u) =
            (eIntegralUnits u : (v.adicCompletion K)ˣ) :=
          (heField u).symm
        _ = y := congrArg Subtype.val huy
        _ = x := hyx

theorem finitePlaceCompletion_valuationMap_eq_zero_of_mem_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ)
    (hx : x ∈ RayClass.localHigherUnitGroup v n) :
    let vK := HeightOneSpectrum.adicAbv K v
    letI : ValuativeRel vK.Completion :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    letI : IsNonarchimedeanLocalField vK.Completion :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
    IsNonarchimedeanLocalField.valuationMap vK.Completion
        (Additive.ofMul
          ((finitePlaceCompletionUnitsContinuousMulEquiv v).symm x)) =
      0 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let : ValuativeRel vK.Completion :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  have hxMap :
      x ∈
        (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          (finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom := by
    dsimp only [vK]
    rw [finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup v n]
    exact hx
  have hxPrincipal :
      (finitePlaceCompletionUnitsContinuousMulEquiv v).symm x ∈
        LocalFieldTheory.fieldPrincipalUnits vK.Completion n :=
    (Subgroup.mem_map_equiv
      (f := (finitePlaceCompletionUnitsContinuousMulEquiv v).toMulEquiv)).mp
        hxMap
  change
    (finitePlaceCompletionUnitsContinuousMulEquiv v).symm x ∈
      (LocalFieldTheory.principalUnits vK.Completion n).map
        (IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion) at hxPrincipal
  rcases hxPrincipal with ⟨u, _hu, hu⟩
  rw [← hu]
  dsimp only
  rw [IsNonarchimedeanLocalField.valuationMap_apply]
  exact
    IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits
      vK.Completion u

variable
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

set_option maxHeartbeats 1000000 in
theorem
    localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup_iff_fieldPrincipalUnits_le_localNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI :=
      LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
    letI :=
      LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    letI : Valued vK.Completion ℝ≥0 :=
      finitePlaceCompletionValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      finitePlaceCompletionValuativeRel vK hvKna
    RayClass.localHigherUnitGroup v n ≤
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v ↔
      LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
        LocalFieldTheory.localNormSubgroup vK.Completion E := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have hprincipal :
      (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          e.toMonoidHom =
        RayClass.localHigherUnitGroup v n := by
    simpa [vK, hvKna, e] using
      (finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
        (K := K) v n)
  rw [← hprincipal]
  change
    (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          e.toMonoidHom ≤
        (LocalFieldTheory.localNormSubgroup
          vK.Completion E).map e.toMonoidHom ↔
      LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
        LocalFieldTheory.localNormSubgroup vK.Completion E
  constructor
  · intro h x hx
    have hex :
        e x ∈
          (LocalFieldTheory.localNormSubgroup
            vK.Completion E).map e.toMonoidHom :=
      h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hex
    exact (e.injective hyx) ▸ hy
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩

end Galois

section Abelian

variable [IsAbelianGalois K L]

noncomputable def ideleClassNormChosenFinitePlaceLocalConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  letI :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  letI :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  letI : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  letI : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  letI : NontriviallyNormedField vK.Completion :=
    AlgebraicNumberTheory.Valuations.absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  letI : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  letI : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  letI : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
  letI : vBase.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  letI : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  letI : vBase.Compatible :=
    Valuation.Compatible.ofValuation vBase
  letI : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
      inferInstance
  letI : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  letI : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  exact LocalClassFieldTheory.localConductorExponent
    vK.Completion E

theorem ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v =
      ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    AlgebraicNumberTheory.Valuations.absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vBase.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  let : vBase.Compatible :=
    Valuation.Compatible.ofValuation vBase
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  change
    ideleClassNormLocalHigherUnitExponent (K := K) (L := L) v =
      LocalClassFieldTheory.localConductorExponent vK.Completion E
  have hbridge (n : ℕ) :
      RayClass.localHigherUnitGroup v n ≤
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v ↔
        LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
          LocalFieldTheory.localNormSubgroup
            vK.Completion E := by
    simpa [vK, hvK, hvKna, w, E] using
      (localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup_iff_fieldPrincipalUnits_le_localNormSubgroup
        (K := K) (L := L) v n)
  apply le_antisymm
  · apply
      ideleClassNormLocalHigherUnitExponent_min
        (K := K) (L := L) v
    exact
      (hbridge
        (LocalClassFieldTheory.localConductorExponent
          vK.Completion E)).2
        (LocalClassFieldTheory.localConductorExponent_spec
          vK.Completion E)
  · apply
      LocalClassFieldTheory.localConductorExponent_min
        vK.Completion E
    exact
      (hbridge
        (ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v)).1
        (ideleClassNormLocalHigherUnitExponent_spec
          (K := K) (L := L) v)

end Abelian

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorRamification
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem
    ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v := by
  constructor
  · intro hzero v
    apply
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v).1
    rw [← ideleClassNormDefiningModulus_apply
      (K := K) (L := L) v, hzero]
    rfl
  · intro hunramified
    ext v
    rw [ideleClassNormDefiningModulus_apply,
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v).2
          (hunramified v)]
    rfl

theorem
    ideleClassNormDefiningModulus_ne_zero_iff_exists_chosenFinitePlace_ramified :
    ideleClassNormDefiningModulus (K := K) (L := L) ≠ 0 ↔
      ∃ v : HeightOneSpectrum (𝓞 K),
        ¬ ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v := by
  rw [ne_eq,
    ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified]
  push Not
  rfl

theorem
    mem_ideleClassNorm_narrowFiniteConductor_support_imp_chosenFinitePlace_ramified
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∈ (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support) :
    ¬ ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  have hvLocal :
      v ∈ (ideleClassNormDefiningModulus
        (K := K) (L := L)).support :=
    ideleClassNorm_narrowFiniteConductor_support_subset_normDefiningModulus_support
      (K := K) (L := L) hv
  exact
    (mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v).1 hvLocal

theorem
    ideleClassNorm_narrowFiniteConductor_eq_zero_of_all_chosenFinitePlaces_unramified
    (hunramified :
      ∀ v : HeightOneSpectrum (𝓞 K),
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) = 0 := by
  have hmodulus :
      ideleClassNormDefiningModulus
          (K := K) (L := L) = 0 :=
    (ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified
      (K := K) (L := L)).2 hunramified
  apply le_antisymm
  · simpa only [hmodulus] using
      (ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
        (K := K) (L := L))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.PrimaryUpow
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma primary_of_upow_eq_unit_mul_pow
    (p q : ℕ) (hq : 0 < q) (K : Type*) [Field K] [NumberField K]
    (a : Kˣ) (s : 𝓞 K) (hs : (s : K) = (a : K))
    (hsmod : ∀ g : G p K, (q : 𝓞 K) ^ 2 ∣ integerAut K g s - 1)
    (Theta : R p K) (c : (𝓞 K)ˣ) (b : Kˣ)
    (hpower : upow p K a Theta = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q) :
    c ∈ UnitQuotient.primaryUnits (𝓞 K) q := by
  have primaryUpowClosed : IsIntegrallyClosed (primaryLocalization (𝓞 K) K q) :=
    primaryLocalizationClosed (𝓞 K) K q
  have primaryUpowFractionRing : IsFractionRing (primaryLocalization (𝓞 K) K q) K :=
    Localization.subalgebra.isFractionRing_ofField K (primaryDenominators (𝓞 K) q) inf_le_right
  obtain ⟨v, hv, hres⟩ := exists_primary_localized_upow p q K a s hs hsmod Theta
  exact primary_of_localized_unit_power (𝓞 K) (primaryLocalization (𝓞 K) K q) K q hq
    (primaryLocalizationResidue (𝓞 K) K q) (primaryLocalizationResidue_algebraMap (𝓞 K) K q)
    v c b (hv.trans hpower) hres

end Catalan.Thaine
end
end


-- Catalan.Classical.Lebesgue.Gaussian
section
namespace Catalan.Lebesgue

lemma lebesgue_solution_parity
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (h : x ^ p = y ^ 2 + 1) : Even y ∧ Odd x := by
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hy : Even y := by
    by_contra hye
    have hyodd : Odd y := (Int.even_or_odd y).resolve_left hye
    have hy2odd : Odd (y ^ 2) := by simpa only [pow_two] using hyodd.mul hyodd
    have hrhs : Even (y ^ 2 + 1) := hy2odd.add_one
    have hxpow : Even (x ^ p) := by
      rw [h]
      exact hrhs
    have hx_even : Even x := by
      by_contra hxe
      have hxodd : Odd x := (Int.even_or_odd x).resolve_left hxe
      exact odd_not_even (x ^ p) (hxodd.pow) hxpow
    obtain ⟨kx, hkx⟩ := hx_even
    obtain ⟨ky, hky⟩ := hyodd
    have hfour : (4 : ℤ) ∣ x ^ p := by
      refine ⟨x ^ (p - 2) * kx ^ 2, ?_⟩
      calc
        x ^ p = x ^ ((p - 2) + 2) :=
          congrArg (fun r : ℕ => x ^ r) (Nat.sub_add_cancel hpgt.le).symm
        _ = x ^ (p - 2) * x ^ 2 := pow_add x (p - 2) 2
        _ = 4 * (x ^ (p - 2) * kx ^ 2) := by rw [hkx]; ring
    obtain ⟨m, hm⟩ := hfour
    rw [h] at hm
    rw [hky] at hm
    have hmod : 4 * (ky ^ 2 + ky) + 2 = 4 * m := by
      nlinarith [hm]
    omega
  have hxpow : Odd (x ^ p) := by
    have hy2 : Even (y ^ 2) := by
      simpa only [pow_two] using hy.mul_left y
    rw [h]
    exact hy2.add_one
  have hx : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hpone : 1 ≤ p := hp.one_le
    have hxpow_even : Even (x ^ p) := by
      have he := Even.mul_left hxe (x ^ (p - 1))
      simpa only [← pow_succ, Nat.sub_add_cancel hpone] using he
    exact odd_not_even (x ^ p) hxpow hxpow_even
  exact ⟨hy, hx⟩

lemma gaussian_conjugate_coprime_of_even (y : ℤ) (hy : Even y) :
    IsCoprime (⟨1, y⟩ : GaussianInt) (⟨1, -y⟩ : GaussianInt) := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨1, -k⟩, ⟨0, -k⟩, ?_⟩
  subst y
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  all_goals ring

lemma gaussian_unit_pow_four (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hre_bound : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have him_bound : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  all_goals
    try
      rw [Zsqrtd.norm_def, hre, him] at hnorm
      norm_num at hnorm
  all_goals
    change ((⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ : GaussianInt) ^ 4) = 1
    rw [hre, him]
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma gaussian_unit_pow_surjective (n : ℕ) (hn : Odd n)
    (u : GaussianIntˣ) : ∃ v : GaussianIntˣ, v ^ n = u := by
  have horder : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one
    (gaussian_unit_pow_four u)
  have hcop4 : n.Coprime 4 := by
    have hcop4' := Nat.Coprime.pow_right 2 hn.coprime_two_left.symm
    norm_num at hcop4'
    exact hcop4'
  have hcop : n.Coprime (orderOf u) := Nat.Coprime.of_dvd_right horder hcop4
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨u ^ m, ?_⟩
  calc
    (u ^ m) ^ n = u ^ (m * n) := (pow_mul u m n).symm
    _ = u ^ (n * m) := by rw [Nat.mul_comm]
    _ = (u ^ n) ^ m := pow_mul u n m
    _ = u := hm

end Catalan.Lebesgue
end


-- Catalan.Classical.Lebesgue.RealPart
section
namespace Catalan.Lebesgue
open scoped BigOperators

lemma gaussian_even_imag_real_ne_one
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re ≠ 1 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let f : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j)
  let s := (Finset.range (p / 2 + 1)).erase 0
  have h1s : 1 ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_range]
    omega
  have hf1 : f 1 ≠ 0 := by
    change (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * v ^ (2 * 1) ≠ 0
    norm_num only [pow_one, mul_one, neg_one_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hp.two_le)))
      (pow_ne_zero 2 hv0)
  have h2prime : Prime (2 : ℤ) := by norm_num
  have horder (j : ℕ) : emultiplicity (2 : ℤ) (f j) =
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
    dsimp only [f]
    rw [mul_assoc, emultiplicity_mul h2prime,
      emultiplicity_of_isUnit_right h2prime.not_isUnit (isUnit_one.neg.pow j), zero_add]
  have hmin : ∀ j ∈ s, j ≠ 1 → emultiplicity (2 : ℤ) (f 1) < emultiplicity (2 : ℤ) (f j) := by
    intro j hj hj1
    have hj' := Finset.mem_erase.mp hj
    have hjlt := Finset.mem_range.mp hj'.2
    have hj2 : 2 ≤ j := by omega
    have hjp : 2 * j ≤ p := by omega
    rw [horder 1, horder j]
    simpa only [mul_one] using lebesgue_even_term_order p j hp hp2 hj2 hjp v hv hv0
  have hnonzero := int_sum_ne_zero_of_unique_min_order s 1 h1s f hf1 hmin
  intro heq
  have hsum : (∑ j ∈ Finset.range (p / 2 + 1), f j) = 1 :=
    (gaussian_re_binomial v p).symm.trans heq
  have hsplit := Finset.sum_erase_add (s := Finset.range (p / 2 + 1)) (f := f)
    (show 0 ∈ Finset.range (p / 2 + 1) by simp)
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ j ∈ s, f j) + f 0 = _ at hsplit
  rw [hf0, hsum] at hsplit
  exact hnonzero (by omega)

end Catalan.Lebesgue
end


-- Catalan.Thaine.NaturalClassificationReduction
section
namespace Catalan.Thaine

lemma natural_classification_of_prime
    (hclass : ∀ p q : ℕ, p.Prime → q.Prime → ∀ x y : ℤ, 1 < x → 1 < y →
      x ^ p = y ^ q + 1 → p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2)
    (a b x y : ℕ) (ha : 1 < a) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (heq : x ^ a - y ^ b = 1) :
    a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 := by
  have hadd : x ^ a = y ^ b + 1 := by omega
  have hxgt : 1 < x := by
    by_contra hnot
    have hxone : x = 1 := by omega
    subst x
    have hpow : 0 < y ^ b := pow_pos hy b
    simp at hadd
    omega
  have hygt : 1 < y := by
    by_contra hnot
    have hyone : y = 1 := by omega
    subst y
    have hpow : x ^ a = 2 := by simpa using hadd
    obtain ⟨_, haone⟩ := Nat.prime_two.pow_eq_iff.mp hpow
    omega
  have hxInt : (1 : ℤ) < (x : ℤ) := by exact_mod_cast hxgt
  have hyInt : (1 : ℤ) < (y : ℤ) := by exact_mod_cast hygt
  have haddInt : (x : ℤ) ^ a = (y : ℤ) ^ b + 1 := by exact_mod_cast hadd
  obtain ⟨ha2, hb3, hx3, hy2⟩ :=
    Catalan.reduce_to_primes hclass (x : ℤ) (y : ℤ) a b ha hb hxInt hyInt haddInt
  have hxNat : x = 3 := by exact_mod_cast hx3
  have hyNat : y = 2 := by exact_mod_cast hy2
  exact ⟨ha2, hb3, hxNat, hyNat⟩

end Catalan.Thaine
end

