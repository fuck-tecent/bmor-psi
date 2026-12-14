import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book099GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorLattice
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

theorem rayClassFiniteCongruenceSubgroup_antitone
    {m n : RayClass.FiniteModulus K} (hmn : m ≤ n) :
    RayClass.finiteCongruenceSubgroup n ≤
      RayClass.finiteCongruenceSubgroup m := by
  intro a ha v
  exact
    RayClass.localHigherUnitGroup_antitone
      (K := K) v (hmn v) (ha v)

theorem rayClassInfiniteCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.infiniteCongruenceSubgroup ≤
      m.infiniteCongruenceSubgroup := by
  intro a ha
  rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff] at ha ⊢
  intro v hv
  exact ha v (hmn.2 hv)

theorem rayClassIdeleCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.ideleCongruenceSubgroup ≤
      m.ideleCongruenceSubgroup := by
  rintro a ⟨haInfinite, haFinite⟩
  exact
    ⟨rayClassInfiniteCongruenceSubgroup_antitone
        (K := K) hmn haInfinite,
      rayClassFiniteCongruenceSubgroup_antitone
        (K := K) hmn.1 haFinite⟩

theorem rayClassCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.congruenceSubgroup ≤
      m.congruenceSubgroup := by
  unfold RayClass.Modulus.congruenceSubgroup
  apply Subgroup.map_mono
  exact
    sup_le
      ((rayClassIdeleCongruenceSubgroup_antitone
        (K := K) hmn).trans le_sup_left)
      le_sup_right

theorem isDefiningModulus_mono
    (H : Subgroup (IdeleClassGroup K))
    {m n : RayClass.Modulus K}
    (hm : IsDefiningModulus H m)
    (hmn : m ≤ n) :
    IsDefiningModulus H n :=
  (rayClassCongruenceSubgroup_antitone
    (K := K) hmn).trans hm

namespace ConductorialSubgroup

theorem narrowFiniteConductor_isDefiningModulus
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) := by
  obtain ⟨m, hm, hfinite⟩ :=
    H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
  apply isDefiningModulus_mono H.1 hm
  exact ⟨hfinite.le, Finset.subset_univ _⟩

theorem inf_narrowFiniteConductor_isDefiningModulus
    (H J : ConductorialSubgroup K) :
    IsDefiningModulus (H.1 ⊓ J.1)
      (RayClass.Modulus.narrowOfFinite
        (H.narrowFiniteConductor ⊔ J.narrowFiniteConductor)) := by
  apply le_inf
  · exact
      isDefiningModulus_mono H.1 H.narrowFiniteConductor_isDefiningModulus
        ⟨le_sup_left, Finset.subset_univ _⟩
  · exact
      isDefiningModulus_mono J.1 J.narrowFiniteConductor_isDefiningModulus
        ⟨le_sup_right, Finset.subset_univ _⟩

noncomputable def inf
  (H J : ConductorialSubgroup K) :
    ConductorialSubgroup K :=
  ⟨H.1 ⊓ J.1,
    ⟨RayClass.Modulus.narrowOfFinite
        (H.narrowFiniteConductor ⊔ J.narrowFiniteConductor),
      H.inf_narrowFiniteConductor_isDefiningModulus J⟩⟩

noncomputable def sup
  (H J : ConductorialSubgroup K) :
    ConductorialSubgroup K :=
  ⟨H.1 ⊔ J.1,
    ⟨RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor,
      H.narrowFiniteConductor_isDefiningModulus.trans le_sup_left⟩⟩

theorem narrowFiniteConductor_inf
    (H J : ConductorialSubgroup K) :
    (H.inf J).narrowFiniteConductor =
      H.narrowFiniteConductor ⊔ J.narrowFiniteConductor := by
  apply le_antisymm
  · exact
      (H.inf J).narrowFiniteConductor_le
        (H.inf_narrowFiniteConductor_isDefiningModulus J)
  · apply sup_le
    · exact
        (H.inf J).narrowFiniteConductor_antitone H (by
          change H.1 ⊓ J.1 ≤ H.1
          exact inf_le_left)
    · exact
        (H.inf J).narrowFiniteConductor_antitone J (by
          change H.1 ⊓ J.1 ≤ J.1
          exact inf_le_right)

theorem narrowFiniteConductor_inf_support
    (H J : ConductorialSubgroup K) :
    (H.inf J).narrowFiniteConductor.support =
      H.narrowFiniteConductor.support ∪
        J.narrowFiniteConductor.support := by
  rw [H.narrowFiniteConductor_inf J, Finsupp.support_sup]

theorem narrowFiniteConductor_sup_le_inf
    (H J : ConductorialSubgroup K) :
    (H.sup J).narrowFiniteConductor ≤
      H.narrowFiniteConductor ⊓ J.narrowFiniteConductor := by
  apply le_inf
  · exact
      H.narrowFiniteConductor_antitone (H.sup J) (by
        change H.1 ≤ H.1 ⊔ J.1
        exact le_sup_left)
  · exact
      J.narrowFiniteConductor_antitone (H.sup J) (by
        change J.1 ≤ H.1 ⊔ J.1
        exact le_sup_right)

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorRayClassMaximality
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type} [Field K] [NumberField K]

local instance
    conductorRayClassMaximality_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

namespace ConductorialSubgroup

noncomputable def narrowFiniteConductorRayClassGroupToQuotient
    (H : ConductorialSubgroup K) :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) →*
      IdeleClassGroup K ⧸ H.1 :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor))
    H.1
    (MonoidHom.id _)
    (show
      RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ≤
        Subgroup.comap (MonoidHom.id _) H.1 from by
      intro x hx
      change x ∈ H.1
      exact H.narrowFiniteConductor_isDefiningModulus hx)

@[simp]
theorem narrowFiniteConductorRayClassGroupToQuotient_mk
    (H : ConductorialSubgroup K)
    (c : IdeleClassGroup K) :
    H.narrowFiniteConductorRayClassGroupToQuotient
      (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
      QuotientGroup.mk' H.1 c :=
  rfl

theorem narrowFiniteConductorRayClassGroupToQuotient_surjective
    (H : ConductorialSubgroup K) :
    Function.Surjective H.narrowFiniteConductorRayClassGroupToQuotient := by
  intro q
  obtain ⟨c, rfl⟩ :=
    QuotientGroup.mk'_surjective H.1 q
  exact
    ⟨QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c,
      rfl⟩

theorem narrowFiniteConductorRayClassGroupToQuotient_ker
    (H : ConductorialSubgroup K) :
    MonoidHom.ker H.narrowFiniteConductorRayClassGroupToQuotient =
      Subgroup.map
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
        H.1 := by
  unfold narrowFiniteConductorRayClassGroupToQuotient
  let N :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)
  let M := H.1
  change
    (QuotientGroup.map N M (MonoidHom.id (IdeleClassGroup K)) _).ker =
      Subgroup.map (QuotientGroup.mk' N) M
  simpa only [Subgroup.comap_id] using
    (QuotientGroup.ker_map (N := N) M
      (MonoidHom.id (IdeleClassGroup K))
      (show N ≤ Subgroup.comap (MonoidHom.id (IdeleClassGroup K)) M from
        fun _ hx => H.narrowFiniteConductor_isDefiningModulus hx))

noncomputable def
    narrowFiniteConductorRayClassSubgroupQuotientEquivIdeleClassQuotient
    (H : ConductorialSubgroup K) :
    (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
          H.1) ≃*
      IdeleClassGroup K ⧸ H.1 :=
  (QuotientGroup.quotientMulEquivOfEq
      H.narrowFiniteConductorRayClassGroupToQuotient_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      H.narrowFiniteConductorRayClassGroupToQuotient
      H.narrowFiniteConductorRayClassGroupToQuotient_surjective)

theorem
    narrowFiniteConductorRayClassGroup_card_eq_subgroupImage_card_mul_quotient_card
    (H : ConductorialSubgroup K) :
    Nat.card (RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
            H.1) *
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hf : Function.Surjective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_surjective
  calc
    Nat.card (RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) * Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ =
        Nat.card
            (Subgroup.map
              (QuotientGroup.mk'
                (RayClass.Modulus.congruenceSubgroup
                  (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
              H.1) *
          Nat.card (IdeleClassGroup K ⧸ H.1) := by
      rw [H.narrowFiniteConductorRayClassGroupToQuotient_ker]

theorem ideleClassQuotient_card_dvd_narrowFiniteConductorRayClassGroup_card
    (H : ConductorialSubgroup K) :
      Nat.card (IdeleClassGroup K ⧸ H.1) ∣
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le H.narrowFiniteConductor_isDefiningModulus

theorem narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq
    (H : ConductorialSubgroup K) :
    Function.Injective H.narrowFiniteConductorRayClassGroupToQuotient ↔
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hfSurjective : Function.Surjective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_surjective
  constructor
  · intro hfInjective
    exact
      Nat.card_congr
        (Equiv.ofBijective f
          ⟨hfInjective, hfSurjective⟩)
  · intro hcard
    exact
      (hfSurjective.bijective_of_nat_card_le hcard.le).1

noncomputable def narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1)) :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ≃*
      IdeleClassGroup K ⧸ H.1 :=
  MulEquiv.ofBijective
    H.narrowFiniteConductorRayClassGroupToQuotient
    ⟨H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
        hcard,
      H.narrowFiniteConductorRayClassGroupToQuotient_surjective⟩

@[simp]
theorem narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq_mk
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (c : IdeleClassGroup K) :
    H.narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq
        hcard
      (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
      QuotientGroup.mk' H.1 c :=
  rfl

theorem
    subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card
    (H : ConductorialSubgroup K) :
    H.1 = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ↔
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  constructor
  · intro hH
    calc
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)).index :=
        (Subgroup.index_eq_card _).symm
      _ = H.1.index := by
        rw [← hH]
      _ = Nat.card (IdeleClassGroup K ⧸ H.1) :=
        Subgroup.index_eq_card H.1
  · intro hcard
    let f := H.narrowFiniteConductorRayClassGroupToQuotient
    have hfInjective : Function.Injective f :=
      H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
        hcard
    apply le_antisymm
    · intro c hc
      have hfc :
          f
              (QuotientGroup.mk'
                (RayClass.Modulus.congruenceSubgroup
                  (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
            1 := by
        change QuotientGroup.mk' H.1 c = 1
        exact (QuotientGroup.eq_one_iff _).2 hc
      have hcOne :
          QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c =
            1 :=
        hfInjective (hfc.trans (map_one f).symm)
      exact (QuotientGroup.eq_one_iff _).1 hcOne
    · exact H.narrowFiniteConductor_isDefiningModulus

theorem
    subgroups_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_quotient_cards
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1)) :
    H.1 = J.1 := by
  calc
    H.1 = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) :=
      H.subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card.2
        hHcard
    _ = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor) :=
      congrArg
        (fun f => RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite f))
        hconductor
    _ = J.1 :=
      (J.subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card.2
        hJcard).symm

def ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1)) :
    (IdeleClassGroup K ⧸ H.1) ≃*
      (IdeleClassGroup K ⧸ J.1) :=
  QuotientGroup.quotientMulEquivOfEq
    (H.subgroups_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_quotient_cards
      J hconductor hHcard hJcard)

@[simp]
theorem
    ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards_mk
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1))
    (c : IdeleClassGroup K) :
    H.ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards
        J hconductor hHcard hJcard
        (QuotientGroup.mk' H.1 c) =
      QuotientGroup.mk' J.1 c :=
  rfl

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.Narrow
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

theorem finiteCongruenceSubgroup_zero :
    finiteCongruenceSubgroup (0 : FiniteModulus K) =
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  ext a
  simp only [mem_finiteCongruenceSubgroup_iff,
    Finsupp.zero_apply, localHigherUnitGroup_zero,
    FiniteIdeleGroup.mem_integralSubgroup_iff]

theorem narrowIdeleCongruenceSubgroup_zero_le_integral :
    (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup ≤
      IdeleGroup.integralAtFinitePlaces (K := K) := by
  rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  intro a ha
  change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
  rw [← finiteCongruenceSubgroup_zero (K := K)]
  exact ha.2

def narrowDenominator :
    Subgroup (IdeleGroup K) :=
  (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup ⊔
    IdeleGroup.principalSubgroup K

abbrev NarrowClassGroup
    (K : Type*) [Field K] [NumberField K] :=
  IdeleGroup K ⧸ narrowDenominator (K := K)

def rayClassGroupNarrowZeroEquivNarrowClassGroup :
    RayClassGroup (Modulus.narrowOfFinite (0 : FiniteModulus K)) ≃*
      NarrowClassGroup K :=
  rayClassGroupEquivIdeleQuotient
    (Modulus.narrowOfFinite (0 : FiniteModulus K))

def narrowToClassGroup :
    NarrowClassGroup K →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (narrowDenominator (K := K))
    (IdeleGroup.idealClass (K := K)) (by
      intro a ha
      rw [narrowDenominator, Subgroup.mem_sup] at ha
      obtain ⟨u, hu, p, hp, rfl⟩ := ha
      obtain ⟨x, rfl⟩ := hp
      rw [MonoidHom.mem_ker]
      rw [map_mul, IdeleGroup.idealClass_principalIdele, mul_one]
      change ClassGroup.mk K (IdeleGroup.fractionalIdeal u) = 1
      have hu' :
          u ∈ IdeleGroup.integralAtFinitePlaces (K := K) :=
        narrowIdeleCongruenceSubgroup_zero_le_integral hu
      rw [← IdeleGroup.fractionalIdeal_ker,
        MonoidHom.mem_ker] at hu'
      rw [hu', map_one])

theorem narrowToClassGroup_mk (a : IdeleGroup K) :
    narrowToClassGroup
      (QuotientGroup.mk' (narrowDenominator (K := K)) a) =
      IdeleGroup.idealClass a :=
  QuotientGroup.lift_mk _ _ _

theorem narrowToClassGroup_surjective :
    Function.Surjective
      (narrowToClassGroup (K := K)) := by
  intro c
  obtain ⟨a, rfl⟩ :=
    IdeleGroup.idealClass_surjective (K := K) c
  exact ⟨QuotientGroup.mk'
    (narrowDenominator (K := K)) a,
    narrowToClassGroup_mk a⟩

abbrev realSignGroup
    (K : Type*) [Field K] [NumberField K] :=
  InfiniteIdeleGroup K ⧸ narrowInfiniteCongruenceSubgroup (K := K)

def infiniteToIdele :
    InfiniteIdeleGroup K →* IdeleGroup K where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

def infiniteToNarrow :
    InfiniteIdeleGroup K →* NarrowClassGroup K :=
  (QuotientGroup.mk' (narrowDenominator (K := K))).comp
    (infiniteToIdele (K := K))

theorem narrowInfiniteCongruenceSubgroup_le_infiniteToNarrow_ker :
    narrowInfiniteCongruenceSubgroup (K := K) ≤
      (infiniteToNarrow (K := K)).ker := by
  intro a ha
  rw [MonoidHom.mem_ker]
  change ((infiniteToIdele (K := K) a :
    IdeleGroup K) : NarrowClassGroup K) = 1
  rw [QuotientGroup.eq_one_iff]
  apply Subgroup.mem_sup_left
  rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  exact ⟨ha, by
    rw [finiteCongruenceSubgroup_zero]
    exact (FiniteIdeleGroup.integralSubgroup (K := K)).one_mem⟩

def signToNarrow :
    realSignGroup K →* NarrowClassGroup K :=
  QuotientGroup.lift (narrowInfiniteCongruenceSubgroup (K := K))
    (infiniteToNarrow (K := K))
    (narrowInfiniteCongruenceSubgroup_le_infiniteToNarrow_ker (K := K))

@[simp]
theorem signToNarrow_mk (a : InfiniteIdeleGroup K) :
    signToNarrow
        (QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K)) a) =
      QuotientGroup.mk' (narrowDenominator (K := K))
        (infiniteToIdele (K := K) a) :=
  QuotientGroup.lift_mk _ _ _

theorem signToNarrow_range_eq_narrowToClassGroup_ker :
    (signToNarrow (K := K)).range =
      (narrowToClassGroup (K := K)).ker := by
  apply le_antisymm
  · rintro z ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowInfiniteCongruenceSubgroup (K := K)) s
    rw [MonoidHom.mem_ker, signToNarrow_mk,
      narrowToClassGroup_mk]
    change ClassGroup.mk K
        (FiniteIdeleGroup.fractionalIdeal (1 :
          FiniteIdeleGroup K)) = 1
    simp
  · intro z hz
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowDenominator (K := K)) z
    rw [MonoidHom.mem_ker, narrowToClassGroup_mk] at hz
    have ha :
        a ∈ IdeleGroup.ordinaryIdealClassSubgroup (K := K) := by
      rw [IdeleGroup.ordinaryIdealClassSubgroup_eq_ker]
      exact hz
    rw [IdeleGroup.ordinaryIdealClassSubgroup,
      Subgroup.mem_sup] at ha
    obtain ⟨u, hu, p, hp, rfl⟩ := ha
    have hfinite :
        (1, u.2) ∈
          (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup := by
      rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
      refine ⟨?_, ?_⟩
      · exact (narrowInfiniteCongruenceSubgroup (K := K)).one_mem
      · rw [finiteCongruenceSubgroup_zero]
        exact hu
    have hfiniteDen :
        (1, u.2) ∈ narrowDenominator (K := K) :=
      Subgroup.mem_sup_left hfinite
    have hpDen :
        p ∈ narrowDenominator (K := K) :=
      Subgroup.mem_sup_right hp
    have huDecomp :
        u = (u.1, 1) * (1, u.2) := by
      ext <;> simp
    have hfiniteQuot :
        QuotientGroup.mk' (narrowDenominator (K := K))
            (1, u.2) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hfiniteDen
    have hpQuot :
        QuotientGroup.mk' (narrowDenominator (K := K)) p = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hpDen
    refine ⟨QuotientGroup.mk'
      (narrowInfiniteCongruenceSubgroup (K := K)) u.1, ?_⟩
    rw [signToNarrow_mk]
    change
      QuotientGroup.mk' (narrowDenominator (K := K))
          (u.1, 1) =
        QuotientGroup.mk' (narrowDenominator (K := K))
          (u * p)
    calc
      QuotientGroup.mk' (narrowDenominator (K := K))
          (u.1, 1) =
          QuotientGroup.mk' (narrowDenominator (K := K)) u := by
            calc
              QuotientGroup.mk' (narrowDenominator (K := K))
                  (u.1, 1) =
                  QuotientGroup.mk' (narrowDenominator (K := K))
                    ((u.1, 1) * (1, u.2)) := by
                      rw [map_mul, hfiniteQuot]
                      exact (mul_one
                        (QuotientGroup.mk' (narrowDenominator (K := K))
                          (u.1, 1))).symm
              _ = QuotientGroup.mk'
                  (narrowDenominator (K := K)) u :=
                congrArg
                  (QuotientGroup.mk'
                    (narrowDenominator (K := K)))
                  huDecomp.symm
      _ = QuotientGroup.mk' (narrowDenominator (K := K))
          (u * p) := by
            rw [map_mul, hpQuot]
            exact (mul_one
              (QuotientGroup.mk' (narrowDenominator (K := K)) u)).symm

def integralUnitToFieldUnit :
    (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K)

theorem toPrincipalIdeal_eq_one_iff_mem_integralUnits
    (x : Kˣ) :
    toPrincipalIdeal (𝓞 K) K x = 1 ↔
      x ∈ (integralUnitToFieldUnit (K := K)).range := by
  constructor
  · intro hx
    have hx' :
        FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 K)) (x : K) =
          FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 K)) (1 : K) := by
      simpa only [coe_toPrincipalIdeal,
        Units.val_one, FractionalIdeal.spanSingleton_one] using
        congrArg Units.val hx
    obtain ⟨u, hu⟩ :=
      (FractionalIdeal.spanSingleton_eq_spanSingleton).mp hx'
    refine ⟨u⁻¹, ?_⟩
    apply Units.ext
    change algebraMap (𝓞 K) K (↑(u⁻¹) : 𝓞 K) = (x : K)
    change algebraMap (𝓞 K) K (u : 𝓞 K) * (x : K) = 1 at hu
    simpa using (eq_inv_of_mul_eq_one_right hu).symm
  · rintro ⟨u, rfl⟩
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 K))
          (algebraMap (𝓞 K) K (u : 𝓞 K)) =
      (1 : FractionalIdeal
        (nonZeroDivisors (𝓞 K)) K)
    rw [← FractionalIdeal.spanSingleton_one]
    apply
      (FractionalIdeal.spanSingleton_eq_spanSingleton).mpr
    refine ⟨u⁻¹, ?_⟩
    change algebraMap (𝓞 K) K (↑(u⁻¹) : 𝓞 K) *
        algebraMap (𝓞 K) K (u : 𝓞 K) = 1
    rw [← map_mul]
    simp

def integralUnitToInfiniteIdele :
    (𝓞 K)ˣ →* InfiniteIdeleGroup K :=
  (MonoidHom.fst _ _).comp
    ((IdeleGroup.principalIdele K).comp
      (integralUnitToFieldUnit (K := K)))

def totallyPositiveUnitSubgroup :
    Subgroup ((𝓞 K)ˣ) :=
  Subgroup.comap (integralUnitToInfiniteIdele (K := K))
    (narrowInfiniteCongruenceSubgroup (K := K))

abbrev IntegralUnitSignGroup :=
  (𝓞 K)ˣ ⧸ totallyPositiveUnitSubgroup (K := K)

def integralUnitToRealSign :
    (𝓞 K)ˣ →* realSignGroup K :=
  (QuotientGroup.mk'
      (narrowInfiniteCongruenceSubgroup (K := K))).comp
    (integralUnitToInfiniteIdele (K := K))

theorem totallyPositiveUnitSubgroup_le_integralUnitToRealSign_ker :
    totallyPositiveUnitSubgroup (K := K) ≤
      (integralUnitToRealSign (K := K)).ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  exact (QuotientGroup.eq_one_iff _).mpr hu

def integralUnitSignToRealSign :
    IntegralUnitSignGroup (K := K) →* realSignGroup K :=
  QuotientGroup.lift
    (totallyPositiveUnitSubgroup (K := K))
    (integralUnitToRealSign (K := K))
    (totallyPositiveUnitSubgroup_le_integralUnitToRealSign_ker
      (K := K))

@[simp]
theorem integralUnitSignToRealSign_mk (u : (𝓞 K)ˣ) :
    integralUnitSignToRealSign
        (QuotientGroup.mk'
          (totallyPositiveUnitSubgroup (K := K)) u) =
      QuotientGroup.mk'
        (narrowInfiniteCongruenceSubgroup (K := K))
        (integralUnitToInfiniteIdele (K := K) u) :=
  QuotientGroup.lift_mk _ _ _

theorem integralUnitSignToRealSign_injective :
    Function.Injective
      (integralUnitSignToRealSign (K := K)) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (totallyPositiveUnitSubgroup (K := K)) x
  obtain ⟨v, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (totallyPositiveUnitSubgroup (K := K)) y
  rw [integralUnitSignToRealSign_mk,
    integralUnitSignToRealSign_mk] at hxy
  have hxy' :
      integralUnitToInfiniteIdele (K := K) u /
          integralUnitToInfiniteIdele (K := K) v ∈
        narrowInfiniteCongruenceSubgroup (K := K) :=
    (QuotientGroup.eq_iff_div_mem
      (N := narrowInfiniteCongruenceSubgroup (K := K))
      (x := integralUnitToInfiniteIdele (K := K) u)
      (y := integralUnitToInfiniteIdele (K := K) v)).mp hxy
  apply
    (QuotientGroup.eq_iff_div_mem
      (N := totallyPositiveUnitSubgroup (K := K))
      (x := u) (y := v)).mpr
  change integralUnitToInfiniteIdele (K := K) (u / v) ∈
    narrowInfiniteCongruenceSubgroup (K := K)
  simpa using hxy'

theorem principalIdele_integralUnit_finite_integral
    (u : (𝓞 K)ˣ) :
    (IdeleGroup.principalIdele K
        (integralUnitToFieldUnit (K := K) u)).2 ∈
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  rw [← FiniteIdeleGroup.fractionalIdeal_ker,
    MonoidHom.mem_ker]
  change IdeleGroup.fractionalIdeal
      (IdeleGroup.principalIdele K
        (integralUnitToFieldUnit (K := K) u)) = 1
  rw [IdeleGroup.fractionalIdeal_principalIdele]
  exact
    (toPrincipalIdeal_eq_one_iff_mem_integralUnits
      (integralUnitToFieldUnit (K := K) u)).mpr
      ⟨u, rfl⟩

theorem signToNarrow_integralUnit (u : (𝓞 K)ˣ) :
    signToNarrow
        (QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K))
          (integralUnitToInfiniteIdele (K := K) u)) = 1 := by
  rw [signToNarrow_mk]
  let p : IdeleGroup K :=
    IdeleGroup.principalIdele K
      (integralUnitToFieldUnit (K := K) u)
  have hp :
      p ∈ IdeleGroup.principalSubgroup K :=
    ⟨integralUnitToFieldUnit (K := K) u, rfl⟩
  have hfinite :
      (1, p.2) ∈
        (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup := by
    rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
    refine ⟨(narrowInfiniteCongruenceSubgroup (K := K)).one_mem, ?_⟩
    rw [finiteCongruenceSubgroup_zero]
    exact principalIdele_integralUnit_finite_integral u
  have hfiniteDen :
      (1, p.2) ∈ narrowDenominator (K := K) :=
    Subgroup.mem_sup_left hfinite
  have hpDen :
      p ∈ narrowDenominator (K := K) :=
    Subgroup.mem_sup_right hp
  have hpDecomp :
      p = (p.1, 1) * (1, p.2) := by
    ext <;> simp
  have hfiniteQuot :
      QuotientGroup.mk' (narrowDenominator (K := K))
          (1, p.2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hfiniteDen
  have hpQuot :
      QuotientGroup.mk' (narrowDenominator (K := K)) p = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hpDen
  change QuotientGroup.mk' (narrowDenominator (K := K))
      (p.1, 1) = 1
  calc
    QuotientGroup.mk' (narrowDenominator (K := K))
        (p.1, 1) =
        QuotientGroup.mk' (narrowDenominator (K := K))
          ((p.1, 1) * (1, p.2)) := by
            rw [map_mul, hfiniteQuot]
            exact (mul_one
              (QuotientGroup.mk' (narrowDenominator (K := K))
                (p.1, 1))).symm
    _ = QuotientGroup.mk' (narrowDenominator (K := K)) p :=
      congrArg
        (QuotientGroup.mk' (narrowDenominator (K := K)))
        hpDecomp.symm
    _ = 1 := hpQuot

theorem integralUnitSignToRealSign_range_eq_signToNarrow_ker :
    (integralUnitSignToRealSign (K := K)).range =
      (signToNarrow (K := K)).ker := by
  apply le_antisymm
  · rintro s ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (totallyPositiveUnitSubgroup (K := K)) q
    rw [MonoidHom.mem_ker,
      integralUnitSignToRealSign_mk]
    exact signToNarrow_integralUnit u
  · intro s hs
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowInfiniteCongruenceSubgroup (K := K)) s
    rw [MonoidHom.mem_ker, signToNarrow_mk] at hs
    have hs' :
        infiniteToIdele (K := K) a ∈
          narrowDenominator (K := K) :=
      (QuotientGroup.eq_one_iff _).mp hs
    rw [narrowDenominator, Subgroup.mem_sup] at hs'
    obtain ⟨c, hc, p, hp, hcp⟩ := hs'
    obtain ⟨x, rfl⟩ := hp
    have hcIntegral :
        c ∈ IdeleGroup.integralAtFinitePlaces (K := K) :=
      narrowIdeleCongruenceSubgroup_zero_le_integral hc
    have hcFractionalIdeal :
        IdeleGroup.fractionalIdeal c = 1 := by
      rw [← MonoidHom.mem_ker,
        IdeleGroup.fractionalIdeal_ker]
      exact hcIntegral
    have hxIdeal :
        toPrincipalIdeal (𝓞 K) K x = 1 := by
      calc
        toPrincipalIdeal (𝓞 K) K x =
            IdeleGroup.fractionalIdeal
              (IdeleGroup.principalIdele K x) :=
          (IdeleGroup.fractionalIdeal_principalIdele x).symm
        _ = IdeleGroup.fractionalIdeal c *
            IdeleGroup.fractionalIdeal
              (IdeleGroup.principalIdele K x) := by
          rw [hcFractionalIdeal, one_mul]
        _ = IdeleGroup.fractionalIdeal
            (c * IdeleGroup.principalIdele K x) := by
          rw [map_mul]
        _ = IdeleGroup.fractionalIdeal
            (infiniteToIdele (K := K) a) :=
          congrArg (IdeleGroup.fractionalIdeal (K := K)) hcp
        _ = 1 := by
          change FiniteIdeleGroup.fractionalIdeal
            (1 : FiniteIdeleGroup K) = 1
          simp
    obtain ⟨u, hu⟩ :=
      (toPrincipalIdeal_eq_one_iff_mem_integralUnits x).mp
        hxIdeal
    have hcInfinite :
        c.1 ∈ narrowInfiniteCongruenceSubgroup (K := K) :=
      by
        rw [← Modulus.infiniteCongruenceSubgroup_narrowOfFinite]
        exact hc.1
    have hcInfiniteQuot :
        QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K)) c.1 = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcInfinite
    have hcpInfinite :
        c.1 * (IdeleGroup.principalIdele K x).1 = a :=
      congrArg Prod.fst hcp
    refine ⟨QuotientGroup.mk'
      (totallyPositiveUnitSubgroup (K := K)) u, ?_⟩
    rw [integralUnitSignToRealSign_mk]
    have huInfinite :
        integralUnitToInfiniteIdele (K := K) u =
          (IdeleGroup.principalIdele K x).1 := by
      change
        (IdeleGroup.principalIdele K
          (integralUnitToFieldUnit (K := K) u)).1 =
          (IdeleGroup.principalIdele K x).1
      rw [hu]
    rw [huInfinite]
    calc
      QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K))
          (IdeleGroup.principalIdele K x).1 =
          QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K))
            (c.1 * (IdeleGroup.principalIdele K x).1) := by
              rw [map_mul, hcInfiniteQuot]
              exact (one_mul
                (QuotientGroup.mk'
                  (narrowInfiniteCongruenceSubgroup (K := K))
                  (IdeleGroup.principalIdele K x).1)).symm
      _ = QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K)) a :=
        congrArg
          (QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K)))
          hcpInfinite

theorem narrowClassGroup_exact_sequence :
    Function.Injective
        (integralUnitSignToRealSign (K := K)) ∧
      (integralUnitSignToRealSign (K := K)).range =
        (signToNarrow (K := K)).ker ∧
      (signToNarrow (K := K)).range =
        (narrowToClassGroup (K := K)).ker ∧
      Function.Surjective (narrowToClassGroup (K := K)) := by
  exact ⟨integralUnitSignToRealSign_injective,
    integralUnitSignToRealSign_range_eq_signToNarrow_ker,
    signToNarrow_range_eq_narrowToClassGroup_ker,
    narrowToClassGroup_surjective⟩

end RayClass
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassField
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def bigHilbertClassFieldNormSubgroup :
    Subgroup (IdeleClassGroup K) :=
  (RayClass.Modulus.narrowOfFinite
    (0 : RayClass.FiniteModulus K)).congruenceSubgroup

instance bigHilbertClassFieldNormSubgroup_normal :
    (bigHilbertClassFieldNormSubgroup (K := K)).Normal := by
  let : IsMulCommutative (IdeleClassGroup K) :=
    IsMulCommutative.of_comm (fun a b => mul_comm a b)
  exact Subgroup.normal_of_isMulCommutative _

theorem bigHilbertClassFieldNormSubgroup_isClosed :
    IsClosed
      ((bigHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  RayClass.isClosed_congruenceSubgroup
    (RayClass.Modulus.narrowOfFinite
      (0 : RayClass.FiniteModulus K))

def bigHilbertClassFieldQuotientEquivNarrowClassGroup :
    IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K) ≃*
      RayClass.NarrowClassGroup K :=
  RayClass.rayClassGroupNarrowZeroEquivNarrowClassGroup

theorem bigHilbertClassFieldNormSubgroup_isDefiningModulus :
    IsDefiningModulus
      (bigHilbertClassFieldNormSubgroup (K := K))
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)) := by
  exact le_rfl

noncomputable def bigHilbertClassFieldConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨bigHilbertClassFieldNormSubgroup (K := K),
    ⟨RayClass.Modulus.narrowOfFinite (0 : RayClass.FiniteModulus K),
      bigHilbertClassFieldNormSubgroup_isDefiningModulus (K := K)⟩⟩

theorem
    bigHilbertClassFieldNormSubgroup_le_iff_narrowFiniteConductor_eq_zero
    (H : ConductorialSubgroup K) :
    bigHilbertClassFieldNormSubgroup (K := K) ≤ H.1 ↔
      H.narrowFiniteConductor = 0 := by
  constructor
  · intro hH
    have hdef :
        IsDefiningModulus H.1
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)) := by
      simpa only [IsDefiningModulus,
        bigHilbertClassFieldNormSubgroup] using hH
    apply le_antisymm
    · exact H.narrowFiniteConductor_le hdef
    · exact bot_le
  · intro hconductor
    have hdef := H.narrowFiniteConductor_isDefiningModulus
    rw [hconductor] at hdef
    simpa only [IsDefiningModulus,
      bigHilbertClassFieldNormSubgroup] using hdef

@[simp]
theorem bigHilbertClassField_narrowFiniteConductor :
    (bigHilbertClassFieldConductorialSubgroup
      (K := K)).narrowFiniteConductor = 0 := by
  apply le_antisymm
  · exact
      (bigHilbertClassFieldConductorialSubgroup
        (K := K)).narrowFiniteConductor_le
        (bigHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassField
section
open scoped NumberField IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

local instance smallHilbertClassFieldIdeleClassGroupIsMulCommutative
    {F : Type*} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

def smallHilbertClassFieldNormSubgroup :
    Subgroup (IdeleClassGroup K) :=
  Subgroup.map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
    (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
      IdeleGroup.principalSubgroup K)

def smallHilbertClassFieldQuotientEquivClassGroup :
    IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K) ≃*
      ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientQuotientEquivQuotient
      (IdeleGroup.principalSubgroup K)
      (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
        IdeleGroup.principalSubgroup K)
      le_sup_right).trans
    (IdeleGroup.quotientIntegralSupPrincipalEquiv (K := K))

theorem smallHilbertClassFieldNormSubgroup_isOpen :
    IsOpen
      ((smallHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) := by
  have hzero :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) :=
    by
      intro a ha
      change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
      rw [← RayClass.finiteCongruenceSubgroup_zero (K := K)]
      exact ha.2
  have hden :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K :=
    hzero.trans le_sup_left
  have hopen :
      IsOpen
        (((IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K) :
          Subgroup (IdeleGroup K)) :
          Set (IdeleGroup K)) :=
    Subgroup.isOpen_mono hden
      (RayClass.isOpen_ideleCongruenceSubgroup 0)
  rw [smallHilbertClassFieldNormSubgroup, Subgroup.coe_map]
  exact QuotientGroup.isOpenMap_coe _ hopen

theorem smallHilbertClassFieldNormSubgroup_isClosed :
    IsClosed
      ((smallHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  (smallHilbertClassFieldNormSubgroup (K := K)).isClosed_of_isOpen
    smallHilbertClassFieldNormSubgroup_isOpen

instance smallHilbertClassFieldNormSubgroupFiniteIndex :
    (smallHilbertClassFieldNormSubgroup (K := K)).FiniteIndex := by
  let : Finite
      (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) :=
    Finite.of_equiv (ClassGroup (𝓞 K))
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

theorem smallHilbertClassFieldQuotient_card_eq_classNumber :
    Nat.card
        (IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) =
      NumberField.classNumber K := by
  rw [NumberField.classNumber]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    (smallHilbertClassFieldQuotientEquivClassGroup (K := K)).toEquiv

theorem
    bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup :
    bigHilbertClassFieldNormSubgroup (K := K) ≤
      smallHilbertClassFieldNormSubgroup (K := K) := by
  rw [bigHilbertClassFieldNormSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    smallHilbertClassFieldNormSubgroup]
  apply Subgroup.map_mono
  exact sup_le
    ((RayClass.narrowIdeleCongruenceSubgroup_zero_le_integral
      (K := K)).trans le_sup_left)
    le_sup_right

theorem smallHilbertClassFieldNormSubgroup_isDefiningModulus :
    IsDefiningModulus
      (smallHilbertClassFieldNormSubgroup (K := K))
      (0 : RayClass.Modulus K) := by
  have hzero :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) := by
    intro a ha
    change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
    rw [← RayClass.finiteCongruenceSubgroup_zero (K := K)]
    exact ha.2
  rw [IsDefiningModulus,
    RayClass.Modulus.congruenceSubgroup,
    smallHilbertClassFieldNormSubgroup]
  exact Subgroup.map_mono (sup_le (hzero.trans le_sup_left) le_sup_right)

noncomputable def smallHilbertClassFieldConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨smallHilbertClassFieldNormSubgroup (K := K),
    ⟨0, smallHilbertClassFieldNormSubgroup_isDefiningModulus (K := K)⟩⟩

noncomputable def
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient :
    (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) →*
      (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) :=
  QuotientGroup.map
    (bigHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup (K := K))
    (MonoidHom.id _)
    (show
      bigHilbertClassFieldNormSubgroup (K := K) ≤
        Subgroup.comap (MonoidHom.id _)
          (smallHilbertClassFieldNormSubgroup (K := K)) from by
      intro x hx
      change x ∈ smallHilbertClassFieldNormSubgroup (K := K)
      exact
        bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup
          (K := K) hx)

@[simp]
theorem bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_mk
    (x : IdeleClassGroup K) :
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) x) =
      QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := K)) x :=
  rfl

theorem
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective :
    Function.Surjective
      (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K)) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (smallHilbertClassFieldNormSubgroup (K := K)) q
  exact
    ⟨QuotientGroup.mk'
        (bigHilbertClassFieldNormSubgroup (K := K)) x, rfl⟩

theorem
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_ker :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) =
      Subgroup.map
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)))
        (smallHilbertClassFieldNormSubgroup (K := K)) := by
  unfold bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
  rw [QuotientGroup.ker_map, Subgroup.comap_id]

theorem smallHilbertClassFieldQuotient_card_dvd_bigHilbertClassFieldQuotient_card :
    Nat.card
        (IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) ∣
      Nat.card
        (IdeleClassGroup K ⧸
          bigHilbertClassFieldNormSubgroup (K := K)) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le
      (bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup
        (K := K))

theorem classNumber_dvd_narrowClassGroup_card :
    NumberField.classNumber K ∣
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    NumberField.classNumber K =
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      (smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)).symm
    _ ∣
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      smallHilbertClassFieldQuotient_card_dvd_bigHilbertClassFieldQuotient_card
        (K := K)
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

theorem narrowClassGroup_card_eq_bigToSmallKernel_card_mul_classNumber :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (MonoidHom.ker
            (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
              (K := K))) *
        NumberField.classNumber K := by
  let f :=
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
      (K := K)
  change
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card (MonoidHom.ker f) *
        NumberField.classNumber K
  have hf : Function.Surjective f :=
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective
      (K := K)
  calc
    Nat.card (RayClass.NarrowClassGroup K) =
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      (Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv).symm
    _ = Nat.card (MonoidHom.ker f) *
        (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ = Nat.card (MonoidHom.ker f) *
        NumberField.classNumber K := by
      rw [smallHilbertClassFieldQuotient_card_eq_classNumber]

theorem
    narrowClassGroup_card_eq_smallHilbertNormImage_card_mul_classNumber :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)))
            (smallHilbertClassFieldNormSubgroup (K := K))) *
        NumberField.classNumber K := by
  rw [narrowClassGroup_card_eq_bigToSmallKernel_card_mul_classNumber,
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_ker]

@[simp]
theorem smallHilbertClassField_narrowFiniteConductor :
    (smallHilbertClassFieldConductorialSubgroup
      (K := K)).narrowFiniteConductor = 0 := by
  apply le_antisymm
  · exact
      (smallHilbertClassFieldConductorialSubgroup
        (K := K)).narrowFiniteConductor_le
        (smallHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldComparison
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem hilbertClassFieldComparison_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable local instance instanceHilbertClassFieldComparison1HilbertClassFieldComparison_ideleClassGroupIsMulCommutative :
    CatalanProofSupport.instanceType (@hilbertClassFieldComparison_ideleClassGroupIsMulCommutative) := @hilbertClassFieldComparison_ideleClassGroupIsMulCommutative


local instance
    hilbertClassFieldComparison_realSignGroupIsMulCommutative :
    IsMulCommutative (RayClass.realSignGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

@[simp]
theorem bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
    (a : IdeleGroup K) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  rfl

@[simp]
theorem smallHilbertClassFieldQuotientEquivClassGroup_mk
    (a : IdeleGroup K) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  rfl

theorem bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
    (q : IdeleClassGroup K ⧸
      bigHilbertClassFieldNormSubgroup (K := K)) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K) q) =
      RayClass.narrowToClassGroup
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q) := by
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (bigHilbertClassFieldNormSubgroup (K := K)) q
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) x
  rw [bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_mk,
    smallHilbertClassFieldQuotientEquivClassGroup_mk,
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk,
    RayClass.narrowToClassGroup_mk]

theorem bigToSmallHilbertQuotient_compatibility :
    (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)).toMonoidHom.comp
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) =
      (RayClass.narrowToClassGroup (K := K)).comp
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
      (K := K) q

def realSignToBigHilbertClassFieldQuotient :
    RayClass.realSignGroup K →*
      (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) :=
  (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.toMonoidHom.comp
    (RayClass.signToNarrow (K := K))

@[simp]
theorem realSignToBigHilbertClassFieldQuotient_apply
    (s : RayClass.realSignGroup K) :
    realSignToBigHilbertClassFieldQuotient (K := K) s =
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm
          (RayClass.signToNarrow (K := K) s) :=
  rfl

theorem
    integralUnitSign_range_eq_realSignToBigHilbertClassFieldQuotient_ker :
    (RayClass.integralUnitSignToRealSign (K := K)).range =
      (realSignToBigHilbertClassFieldQuotient (K := K)).ker := by
  calc
    (RayClass.integralUnitSignToRealSign (K := K)).range =
        (RayClass.signToNarrow (K := K)).ker :=
      RayClass.integralUnitSignToRealSign_range_eq_signToNarrow_ker
        (K := K)
    _ = (realSignToBigHilbertClassFieldQuotient (K := K)).ker := by
      ext s
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      change
        RayClass.signToNarrow (K := K) s = 1 ↔
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)).symm
              (RayClass.signToNarrow (K := K) s) = 1
      constructor
      · intro hs
        rw [hs, map_one]
      · intro hs
        apply
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)).symm.injective
        simpa only [map_one] using hs

theorem
    realSignToBigHilbertClassFieldQuotient_range_le_bigToSmallHilbertKernel :
    (realSignToBigHilbertClassFieldQuotient (K := K)).range ≤
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  rintro q ⟨s, rfl⟩
  rw [MonoidHom.mem_ker]
  apply
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).injective
  rw [
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup,
    realSignToBigHilbertClassFieldQuotient_apply,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).apply_symm_apply,
    map_one]
  apply MonoidHom.mem_ker.mp
  rw [← RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
  exact ⟨s, rfl⟩

theorem
    bigToSmallHilbertKernel_le_realSignToBigHilbertClassFieldQuotient_range :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) ≤
      (realSignToBigHilbertClassFieldQuotient (K := K)).range := by
  intro q hq
  have hnarrow :
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q ∈
        (RayClass.narrowToClassGroup (K := K)).ker := by
    rw [MonoidHom.mem_ker]
    rw [←
      bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
        (K := K) q]
    rw [MonoidHom.mem_ker.mp hq, map_one]
  have hsign :
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q ∈
        (RayClass.signToNarrow (K := K)).range := by
    rw [RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
    exact hnarrow
  obtain ⟨s, hs⟩ := hsign
  refine ⟨s, ?_⟩
  change
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm
        (RayClass.signToNarrow (K := K) s) = q
  rw [hs,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm_apply_apply]

theorem
    realSignToBigHilbertClassFieldQuotient_range_eq_bigToSmallHilbertKernel :
    (realSignToBigHilbertClassFieldQuotient (K := K)).range =
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  exact le_antisymm
    (realSignToBigHilbertClassFieldQuotient_range_le_bigToSmallHilbertKernel
      (K := K))
    (bigToSmallHilbertKernel_le_realSignToBigHilbertClassFieldQuotient_range
      (K := K))

theorem hilbertClassFieldSign_exact_sequence :
    Function.Injective
        (RayClass.integralUnitSignToRealSign (K := K)) ∧
      (RayClass.integralUnitSignToRealSign (K := K)).range =
        (realSignToBigHilbertClassFieldQuotient (K := K)).ker ∧
      (realSignToBigHilbertClassFieldQuotient (K := K)).range =
        MonoidHom.ker
          (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
            (K := K)) ∧
      Function.Surjective
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  exact
    ⟨RayClass.integralUnitSignToRealSign_injective,
      integralUnitSign_range_eq_realSignToBigHilbertClassFieldQuotient_ker
        (K := K),
      realSignToBigHilbertClassFieldQuotient_range_eq_bigToSmallHilbertKernel
        (K := K),
      bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective
        (K := K)⟩

theorem bigHilbertQuotientEquiv_mem_narrowClassKernel
    (q : MonoidHom.ker
      (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K))) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K) q.1 ∈
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  rw [MonoidHom.mem_ker]
  rw [←
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
      (K := K) q.1]
  rw [MonoidHom.mem_ker.mp q.2, map_one]

theorem bigHilbertQuotientEquiv_symm_mem_bigToSmallKernel
    (c : MonoidHom.ker
      (RayClass.narrowToClassGroup (K := K))) :
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm c.1 ∈
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  rw [MonoidHom.mem_ker]
  apply
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).injective
  rw [
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).apply_symm_apply,
    MonoidHom.mem_ker.mp c.2, map_one]

def bigToSmallHilbertKernelEquivNarrowClassKernel :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) ≃*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) where
  toFun q :=
    ⟨bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K) q.1,
      bigHilbertQuotientEquiv_mem_narrowClassKernel
        (K := K) q⟩
  invFun c :=
    ⟨(bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm c.1,
      bigHilbertQuotientEquiv_symm_mem_bigToSmallKernel
        (K := K) c⟩
  left_inv q := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm_apply_apply q.1
  right_inv c := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).apply_symm_apply c.1
  map_mul' q r := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).map_mul q.1 r.1

theorem signToNarrow_mem_narrowClassKernel
    (s : RayClass.realSignGroup K) :
    RayClass.signToNarrow (K := K) s ∈
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  rw [←
    RayClass.signToNarrow_range_eq_narrowToClassGroup_ker
      (K := K)]
  exact ⟨s, rfl⟩

def realSignToNarrowClassKernel :
    RayClass.realSignGroup K →*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) where
  toFun s :=
    ⟨RayClass.signToNarrow (K := K) s,
      signToNarrow_mem_narrowClassKernel (K := K) s⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (RayClass.signToNarrow (K := K))
  map_mul' s t := by
    apply Subtype.ext
    exact map_mul (RayClass.signToNarrow (K := K)) s t

@[simp]
theorem realSignToNarrowClassKernel_apply
    (s : RayClass.realSignGroup K) :
    (realSignToNarrowClassKernel (K := K) s :
      RayClass.NarrowClassGroup K) =
      RayClass.signToNarrow (K := K) s :=
  rfl

theorem realSignToNarrowClassKernel_surjective :
    Function.Surjective
      (realSignToNarrowClassKernel (K := K)) := by
  intro c
  have hc :
      c.1 ∈ (RayClass.signToNarrow (K := K)).range := by
    rw [RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
    exact c.2
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  apply Subtype.ext
  exact hs

theorem realSignToNarrowClassKernel_ker :
    (realSignToNarrowClassKernel (K := K)).ker =
      (RayClass.signToNarrow (K := K)).ker := by
  ext s
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro hs
    exact congrArg Subtype.val hs
  · intro hs
    apply Subtype.ext
    exact hs

def realSignModuloIntegralUnitSignsEquivNarrowClassKernel :
    RayClass.realSignGroup K ⧸
        (RayClass.integralUnitSignToRealSign (K := K)).range ≃*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  let f := realSignToNarrowClassKernel (K := K)
  have hf : Function.Surjective f :=
    realSignToNarrowClassKernel_surjective (K := K)
  have hker :
      (RayClass.integralUnitSignToRealSign (K := K)).range =
        f.ker := by
    calc
      (RayClass.integralUnitSignToRealSign (K := K)).range =
          (RayClass.signToNarrow (K := K)).ker :=
        RayClass.integralUnitSignToRealSign_range_eq_signToNarrow_ker
          (K := K)
      _ = f.ker :=
        (realSignToNarrowClassKernel_ker (K := K)).symm
  exact
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (φ := f) hf)

def realSignModuloIntegralUnitSignsEquivBigToSmallHilbertKernel :
    RayClass.realSignGroup K ⧸
        (RayClass.integralUnitSignToRealSign (K := K)).range ≃*
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) :=
  (realSignModuloIntegralUnitSignsEquivNarrowClassKernel
      (K := K)).trans
    (bigToSmallHilbertKernelEquivNarrowClassKernel
      (K := K)).symm

theorem bigToSmallHilbertKernel_card_eq_realSignQuotient_card :
    Nat.card
        (MonoidHom.ker
          (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
            (K := K))) =
      Nat.card
        (RayClass.realSignGroup K ⧸
          (RayClass.integralUnitSignToRealSign (K := K)).range) :=
  (Nat.card_congr
    (realSignModuloIntegralUnitSignsEquivBigToSmallHilbertKernel
      (K := K)).toEquiv).symm

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldNaturality
section
open scoped NumberField NumberField.LiesOver Classical TensorProduct

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M]

private theorem narrowClassGroupEquivOnNaturalityRepresentative
    (a : IdeleGroup K) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a :=
  rfl

private noncomputable def infinitePlaceCompletionCongrHom
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M) :
    (W.comap e.toRingHom).Completion →+*
      W.Completion := by
  letI : Algebra K M :=
    e.toRingHom.toAlgebra
  let v :=
    W.comap e.toRingHom
  letI : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  exact
    AbsoluteValue.Completion.map v.1 W.1

private theorem infinitePlaceCompletionCongrHom_algebraMap
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (x : K) :
    infinitePlaceCompletionCongrHom e W
        (algebraMap K (W.comap e.toRingHom).Completion x) =
      algebraMap M W.Completion (e x) := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  change
    AbsoluteValue.Completion.map v.1 W.1
        (algebraMap K v.Completion x) =
      algebraMap M W.Completion
        (algebraMap K M x)
  have hx :
      algebraMap K v.Completion x =
        ((WithAbs.toAbs v.1 x : WithAbs v.1) :
          v.Completion) := by
    rw [AbsoluteValue.Completion.algebraMap_def]
    rfl
  rw [hx,
    NumberField.LiesOver.completionMap_coe
      (v := v) (w := W)]
  rw [AbsoluteValue.Completion.algebraMap_def]
  rfl

private theorem
    relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr_infiniteComponent_tmul
    (e : K ≃ₐ[ℚ] M)
    (b : NumberField.AdeleRing (𝓞 ℚ) ℚ)
    (x : K)
    (W : InfinitePlace M) :
    (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M) (b ⊗ₜ[ℚ] e x)).1 W =
      infinitePlaceCompletionCongrHom e W
        ((relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) (b ⊗ₜ[ℚ] x)).1
            (W.comap e.toRingHom)) := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  change
    (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M) (b ⊗ₜ[ℚ] e x)).1 W =
      AbsoluteValue.Completion.map v.1 W.1
        ((relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) (b ⊗ₜ[ℚ] x)).1 v)
  let qv :=
    infinitePlaceBelow (K := ℚ) v
  let qW :=
    infinitePlaceBelow (K := ℚ) W
  have hW :
      infinitePlaceBelow (K := K) W = v :=
    rfl
  have hq : qv = qW := by
    dsimp only [qv, qW]
    rw [← hW]
    exact
      infinitePlaceBelow_infinitePlaceBelow
        (K := ℚ) (M := K) (L := M) W
  let : v.1.LiesOver qv.1 :=
    ⟨rfl⟩
  let : W.1.LiesOver qW.1 :=
    ⟨rfl⟩
  let : W.1.LiesOver qv.1 :=
    ⟨congrArg (fun q : InfinitePlace ℚ => q.1) hq.symm⟩
  have hxMap :
      AbsoluteValue.Completion.map v.1 W.1
          (algebraMap K v.Completion x) =
        algebraMap M W.Completion (e x) := by
    simpa only [infinitePlaceCompletionCongrHom] using
      infinitePlaceCompletionCongrHom_algebraMap e W x
  have hcomponent
      (qv' : InfinitePlace ℚ)
      (h : qv' = qW)
      [v.1.LiesOver qv'.1] :
      AbsoluteValue.Completion.map qW.1 W.1 (b.1 qW) *
          algebraMap M W.Completion (e x) =
        AbsoluteValue.Completion.map v.1 W.1
            (AbsoluteValue.Completion.map qv'.1 v.1 (b.1 qv') *
              algebraMap K v.Completion x) := by
    subst qv'
    have hcomp :
        AbsoluteValue.Completion.map v.1 W.1
            (AbsoluteValue.Completion.map qW.1 v.1 (b.1 qW)) =
          AbsoluteValue.Completion.map qW.1 W.1 (b.1 qW) := by
      convert
        (infinitePlaceCompletionMap_comp_apply
          (K := ℚ) (M := K) (L := M) W (b.1 qW)) using 1
      rfl
    rw [map_mul, hcomp, hxMap]
  rw [relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul,
    relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul]
  exact hcomponent qv hq

private theorem adeleCongr_infiniteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : NumberField.AdeleRing (𝓞 K) K)
    (W : InfinitePlace M) :
    (adeleCongr e a).1 W =
      infinitePlaceCompletionCongrHom e W
        (a.1 (W.comap e.toRingHom)) := by
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let componentK :=
    (infiniteAdeleComponentAlgHom v).toAddMonoidHom
  let componentM :=
    (infiniteAdeleComponentAlgHom W).toAddMonoidHom
  change
    componentM (adeleCongr e a) =
      infinitePlaceCompletionCongrHom e W (componentK a)
  let z :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm a
  have ha :
      relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z = a :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).apply_symm_apply a
  have htransport :
      componentM
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := M)
            (relativeAdeleCongr (K := ℚ) e z)) =
        componentM
          (adeleCongr e
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K) z)) :=
    congrArg componentM
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr e z)
  rw [← ha, ← htransport]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, Prod.fst_add, Pi.add_apply] using
        congrArg₂ (· + ·) hx hy
  | tmul b x =>
      exact
        relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr_infiniteComponent_tmul
          e b x W

private theorem ideleCongr_infiniteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K)
    (W : InfinitePlace M) :
    IdeleGroup.infiniteComponent W (ideleCongr e a) =
      Units.map
        (infinitePlaceCompletionCongrHom e W).toMonoidHom
        (IdeleGroup.infiniteComponent
          (W.comap e.toRingHom) a) := by
  apply Units.ext
  exact
    adeleCongr_infiniteComponent e
      (((IdeleGroup.equivAdeleRingUnits
        (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
        NumberField.AdeleRing (𝓞 K) K)) W

private theorem
    infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (hW : W.IsReal)
    (x : (W.comap e.toRingHom).Completion) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
        (infinitePlaceCompletionCongrHom e W x) =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal
        (hW.comap e.toRingHom) x := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W (hW.comap e.toRingHom)
  have hComplex :
      InfinitePlace.Completion.extensionEmbedding W
          (AbsoluteValue.Completion.map v.1 W.1 x) =
        InfinitePlace.Completion.extensionEmbedding v x := by
    rw [← AbsoluteValue.Completion.algebraMap_eq_of_liesOver v.1 W.1]
    exact InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        (v := v) (w := W) (φ := InfinitePlace.Completion.extensionEmbedding W) (x := x)
  apply Complex.ofReal_injective
  simpa only [
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply,
    infinitePlaceCompletionCongrHom] using hComplex

private theorem
    infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (x : (W.comap e.toRingHom).Completionˣ) :
    Units.map
          (infinitePlaceCompletionCongrHom e W).toMonoidHom x ∈
        RayClass.infinitePositiveSubgroup W ↔
      x ∈
        RayClass.infinitePositiveSubgroup
          (W.comap e.toRingHom) := by
  rw [RayClass.mem_infinitePositiveSubgroup_iff,
    RayClass.mem_infinitePositiveSubgroup_iff]
  constructor
  · intro h hv
    have hW :
        W.IsReal :=
      (InfinitePlace.isReal_comap_iff
        e.toRingEquiv).1 hv
    have hpos :=
      h hW
    change
      0 <
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
          (infinitePlaceCompletionCongrHom e W
            (x : (W.comap e.toRingHom).Completion)) at hpos
    rw [
      infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
        e W hW] at hpos
    simpa only using hpos
  · intro h hW
    have hv :
        (W.comap e.toRingHom).IsReal :=
      hW.comap e.toRingHom
    have hpos :=
      h hv
    change
      0 <
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
          (infinitePlaceCompletionCongrHom e W
            (x : (W.comap e.toRingHom).Completion))
    rw [
      infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
        e W hW]
    simpa only using hpos

private theorem ideleCongr_mem_infiniteCongruenceSubgroup_iff
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    (ideleCongr e a).1 ∈
        RayClass.narrowInfiniteCongruenceSubgroup (K := M) ↔
      a.1 ∈
        RayClass.narrowInfiniteCongruenceSubgroup (K := K) := by
  rw [RayClass.mem_narrowInfiniteCongruenceSubgroup_iff,
    RayClass.mem_narrowInfiniteCongruenceSubgroup_iff]
  constructor
  · intro h v
    let W : InfinitePlace M :=
      v.comap e.symm.toRingHom
    have hcomap :
        W.comap e.toRingHom = v := by
      change
        (v.comap e.symm.toRingHom).comap e.toRingHom = v
      rw [← InfinitePlace.comap_comp]
      convert InfinitePlace.comap_id v using 1
      ext x
      change v.1 (e.symm (e x)) = v.1 x
      exact congrArg v.1 (e.symm_apply_apply x)
    have hW :
        IdeleGroup.infiniteComponent W (ideleCongr e a) ∈
          RayClass.infinitePositiveSubgroup W := by
      simpa only [IdeleGroup.infiniteComponent_apply] using h W
    rw [ideleCongr_infiniteComponent] at hW
    have hv :=
      (infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
        e W
        (IdeleGroup.infiniteComponent
          (W.comap e.toRingHom) a)).1 hW
    rw [hcomap] at hv
    simpa only [IdeleGroup.infiniteComponent_apply] using hv
  · intro h W
    have hW :
        IdeleGroup.infiniteComponent W (ideleCongr e a) ∈
          RayClass.infinitePositiveSubgroup W := by
      rw [ideleCongr_infiniteComponent]
      apply
        (infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
          e W
          (IdeleGroup.infiniteComponent
            (W.comap e.toRingHom) a)).2
      simpa only [IdeleGroup.infiniteComponent_apply] using
        h (W.comap e.toRingHom)
    simpa only [IdeleGroup.infiniteComponent_apply] using hW

private theorem ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    ideleCongr e a ∈
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ↔
      a ∈
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup := by
  have hfinite :=
    ideleCongr_mem_integralAtFinitePlaces_iff e a
  change
    (ideleCongr e a).2 ∈
          FiniteIdeleGroup.integralSubgroup (K := M) ↔
      a.2 ∈
        FiniteIdeleGroup.integralSubgroup (K := K) at hfinite
  have hfiniteZero :
      (ideleCongr e a).2 ∈
            RayClass.finiteCongruenceSubgroup
              (0 : RayClass.FiniteModulus M) ↔
        a.2 ∈
          RayClass.finiteCongruenceSubgroup
            (0 : RayClass.FiniteModulus K) := by
    simpa only [RayClass.finiteCongruenceSubgroup_zero] using
      hfinite
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite,
    RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  exact
    and_congr
      (ideleCongr_mem_infiniteCongruenceSubgroup_iff e a)
      hfiniteZero

private theorem ideleCongruenceSubgroup_zero_map_ideleCongr
    (e : K ≃ₐ[ℚ] M) :
    ((RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup).map
          (ideleCongr e).toMonoidHom =
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact
      (ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
        e a).2 ha
  · intro hb
    let a : IdeleGroup K :=
      (ideleCongr e).symm b
    refine ⟨a, ?_, ?_⟩
    · apply
        (ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
          e a).1
      simpa only [a, (ideleCongr e).apply_symm_apply] using hb
    · exact
        (ideleCongr e).apply_symm_apply b

private theorem narrowDenominator_map_ideleCongr
    (e : K ≃ₐ[ℚ] M) :
    (RayClass.narrowDenominator (K := K)).map
        (ideleCongr e).toMonoidHom =
      RayClass.narrowDenominator (K := M) := by
  rw [RayClass.narrowDenominator,
    RayClass.narrowDenominator,
    Subgroup.map_sup,
    ideleCongruenceSubgroup_zero_map_ideleCongr]
  apply congrArg
    (fun H =>
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ⊔ H)
  change
    (IdeleGroup.principalSubgroup K).map
        (ideleCongr e) =
      IdeleGroup.principalSubgroup M
  exact idelePrincipalSubgroup_map_congr e

theorem bigHilbertClassFieldNormSubgroup_map_ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertClassFieldNormSubgroup (K := K)).map
        (ideleClassCongr e).toMonoidHom =
      bigHilbertClassFieldNormSubgroup (K := M) := by
  have hcomp :
      (ideleClassCongr e).toMonoidHom.comp
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)) =
        (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup M)).comp
          (ideleCongr e).toMonoidHom := by
    ext a
    exact ideleClassCongr_mk e a
  rw [bigHilbertClassFieldNormSubgroup,
    bigHilbertClassFieldNormSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_map, hcomp,
    ← Subgroup.map_map]
  rw [show
      ((RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K).map
            (ideleCongr e).toMonoidHom =
        (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup M by
    simpa only [RayClass.narrowDenominator] using
      narrowDenominator_map_ideleCongr e]

noncomputable def bigHilbertClassFieldQuotientCongr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) ≃*
      (IdeleClassGroup M ⧸
        bigHilbertClassFieldNormSubgroup (K := M)) :=
  QuotientGroup.congr
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup (K := M))
    (ideleClassCongr e)
    (bigHilbertClassFieldNormSubgroup_map_ideleClassCongr e)

@[simp]
theorem bigHilbertClassFieldQuotientCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (c : IdeleClassGroup K) :
    bigHilbertClassFieldQuotientCongr e
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) =
      QuotientGroup.mk'
        (bigHilbertClassFieldNormSubgroup (K := M))
        (ideleClassCongr e c) :=
  rfl

noncomputable def bigHilbertNarrowClassGroupCongr
    (e : K ≃ₐ[ℚ] M) :
    RayClass.NarrowClassGroup K ≃*
      RayClass.NarrowClassGroup M :=
  (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm |>.trans
    ((bigHilbertClassFieldQuotientCongr e).trans
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)))

@[simp]
theorem bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
    (e : K ≃ₐ[ℚ] M)
    (q : IdeleClassGroup K ⧸
      bigHilbertClassFieldNormSubgroup (K := K)) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)
        (bigHilbertClassFieldQuotientCongr e q) =
      bigHilbertNarrowClassGroupCongr e
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q) := by
  simp only [bigHilbertNarrowClassGroupCongr,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

theorem
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality_hom
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)).toMonoidHom.comp
        (bigHilbertClassFieldQuotientCongr
          (K := K) (M := M) e).toMonoidHom =
      (bigHilbertNarrowClassGroupCongr
        (K := K) (M := M) e).toMonoidHom.comp
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
      (K := K) (M := M) e q

@[simp]
theorem bigHilbertNarrowClassGroupCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    bigHilbertNarrowClassGroupCongr e
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K)) a) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := M))
        (ideleCongr e a) := by
  let q :
      IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K) :=
    QuotientGroup.mk'
      (bigHilbertClassFieldNormSubgroup (K := K))
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a)
  calc
    bigHilbertNarrowClassGroupCongr e
          (QuotientGroup.mk'
            (RayClass.narrowDenominator (K := K)) a) =
        bigHilbertNarrowClassGroupCongr e
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K) q) := by
              simp only [q,
                narrowClassGroupEquivOnNaturalityRepresentative]
    _ =
        bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := M)
          (bigHilbertClassFieldQuotientCongr e q) :=
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
        e q).symm
    _ =
        QuotientGroup.mk'
          (RayClass.narrowDenominator (K := M))
          (ideleCongr e a) := by
      simp only [q, bigHilbertClassFieldQuotientCongr_mk,
        ideleClassCongr_mk,
        narrowClassGroupEquivOnNaturalityRepresentative]

theorem bigHilbertNarrowClassGroupCongr_naturality
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertNarrowClassGroupCongr e).toMonoidHom.comp
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))) =
      (QuotientGroup.mk'
        (RayClass.narrowDenominator (K := M))).comp
          (ideleCongr e).toMonoidHom := by
  ext a
  exact bigHilbertNarrowClassGroupCongr_mk e a

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldNaturality
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

theorem smallHilbertNaturalityIdeleClassIsMulCommutative
    {F : Type*} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable local instance instanceSmallHilbertClassFieldNaturality1SmallHilbertNaturalityIdeleClassIsMulCommutative :
    CatalanProofSupport.instanceType (@smallHilbertNaturalityIdeleClassIsMulCommutative) := @smallHilbertNaturalityIdeleClassIsMulCommutative


variable
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M]

theorem smallHilbertClassFieldNormSubgroup_map_ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassFieldNormSubgroup (K := K)).map
        (ideleClassCongr e).toMonoidHom =
      smallHilbertClassFieldNormSubgroup (K := M) := by
  simpa only [smallHilbertClassFieldNormSubgroup,
    IdeleGroup.ordinaryIdealClassSubgroup] using
    ordinaryIdealClassSubgroup_image_map_ideleClassCongr e

noncomputable def smallHilbertClassFieldQuotientCongr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) ≃*
      (IdeleClassGroup M ⧸
        smallHilbertClassFieldNormSubgroup (K := M)) :=
  QuotientGroup.congr
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup (K := M))
    (ideleClassCongr e)
    (smallHilbertClassFieldNormSubgroup_map_ideleClassCongr e)

@[simp]
theorem smallHilbertClassFieldQuotientCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (c : IdeleClassGroup K) :
    smallHilbertClassFieldQuotientCongr e
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) =
      QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := M))
        (ideleClassCongr e c) :=
  rfl

noncomputable def smallHilbertClassGroupCongr
    (e : K ≃ₐ[ℚ] M) :
    ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 M) :=
  (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm |>.trans
    ((smallHilbertClassFieldQuotientCongr e).trans
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)))

@[simp]
theorem smallHilbertClassFieldQuotientEquivClassGroup_naturality
    (e : K ≃ₐ[ℚ] M)
    (q : IdeleClassGroup K ⧸
      smallHilbertClassFieldNormSubgroup (K := K)) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)
        (smallHilbertClassFieldQuotientCongr e q) =
      smallHilbertClassGroupCongr e
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K) q) := by
  simp [smallHilbertClassGroupCongr]

theorem smallHilbertClassFieldQuotientEquivClassGroup_naturality_hom
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)).toMonoidHom.comp
        (smallHilbertClassFieldQuotientCongr
          (K := K) (M := M) e).toMonoidHom =
      (smallHilbertClassGroupCongr
        (K := K) (M := M) e).toMonoidHom.comp
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    smallHilbertClassFieldQuotientEquivClassGroup_naturality
      (K := K) (M := M) e q

@[simp]
theorem smallHilbertClassGroupCongr_idealClass
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    smallHilbertClassGroupCongr e
        (IdeleGroup.idealClass a) =
      IdeleGroup.idealClass (ideleCongr e a) := by
  let q :
      IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K) :=
    QuotientGroup.mk'
      (smallHilbertClassFieldNormSubgroup (K := K))
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a)
  calc
    smallHilbertClassGroupCongr e
          (IdeleGroup.idealClass a) =
        smallHilbertClassGroupCongr e
          (smallHilbertClassFieldQuotientEquivClassGroup
            (K := K) q) := by
              simp only [q,
                smallHilbertClassFieldQuotientEquivClassGroup_mk]
    _ =
        smallHilbertClassFieldQuotientEquivClassGroup
          (K := M)
          (smallHilbertClassFieldQuotientCongr e q) :=
      (smallHilbertClassFieldQuotientEquivClassGroup_naturality
        e q).symm
    _ = IdeleGroup.idealClass (ideleCongr e a) := by
      simp only [q, smallHilbertClassFieldQuotientCongr_mk,
        ideleClassCongr_mk,
        smallHilbertClassFieldQuotientEquivClassGroup_mk]

theorem smallHilbertClassGroupCongr_naturality
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassGroupCongr e).toMonoidHom.comp
        (IdeleGroup.idealClass (K := K)) =
      (IdeleGroup.idealClass (K := M)).comp
        (ideleCongr e).toMonoidHom := by
  ext a
  exact smallHilbertClassGroupCongr_idealClass e a

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.TotalRamification
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma inertia_and_unique_prime_of_ramification_degree
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal]
    (he : P.asIdeal.ramificationIdx (𝓞 F) = Module.finrank F L) :
    P.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      ∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver v.asIdeal → Q = P := by
  have htotal := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    IsGalois.card_aut_eq_finrank, he] at htotal
  have hdegree : 0 < Module.finrank F L := Module.finrank_pos
  have hcancel : (v.asIdeal.primesOver (𝓞 L)).ncard * P.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    apply mul_right_cancel₀ hdegree.ne'
    calc
      ((v.asIdeal.primesOver (𝓞 L)).ncard * P.asIdeal.inertiaDeg (𝓞 F)) *
          Module.finrank F L =
        (v.asIdeal.primesOver (𝓞 L)).ncard *
          (Module.finrank F L * P.asIdeal.inertiaDeg (𝓞 F)) := by ring
      _ = Module.finrank F L := htotal
      _ = 1 * Module.finrank F L := by rw [one_mul]
  have hcard : (v.asIdeal.primesOver (𝓞 L)).ncard = 1 :=
    Nat.dvd_one.mp ⟨P.asIdeal.inertiaDeg (𝓞 F), hcancel.symm⟩
  have hf : P.asIdeal.inertiaDeg (𝓞 F) = 1 := by simpa only [hcard, one_mul] using hcancel
  refine ⟨hf, ?_⟩
  intro Q hQ
  obtain ⟨J, hJ⟩ := Set.ncard_eq_one.mp hcard
  have hPmem : P.asIdeal ∈ v.asIdeal.primesOver (𝓞 L) := ⟨P.isPrime, inferInstance⟩
  have hQmem : Q.asIdeal ∈ v.asIdeal.primesOver (𝓞 L) := ⟨Q.isPrime, hQ⟩
  rw [hJ, Set.mem_singleton_iff] at hPmem hQmem
  exact HeightOneSpectrum.ext (hQmem.trans hPmem.symm)

lemma residue_card_eq_of_inertia_one
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal] (hf : P.asIdeal.inertiaDeg (𝓞 F) = 1) :
    Nat.card (𝓞 L ⧸ P.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) := by
  let totalResidueFieldBase : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let totalResidueFieldTop : Field (𝓞 L ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hdim : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal P.asIdeal]
    exact hf
  have hbij : Function.Bijective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal)) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim
  exact (Nat.card_congr (Equiv.ofBijective
    (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal)) hbij)).symm

end Catalan.Thaine
end
end


-- Catalan.Thaine.ResidueExtension
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma exists_residue_extension_of_inertia_one
    (F L k : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Field k]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal] (hf : P.asIdeal.inertiaDeg (𝓞 F) = 1)
    (red : 𝓞 F →+* k) (hsurj : Function.Surjective red) (hker : RingHom.ker red = v.asIdeal) :
    ∃ redL : 𝓞 L →+* k, Function.Surjective redL ∧ RingHom.ker redL = P.asIdeal ∧
      ∀ x : 𝓞 F, redL (algebraMap (𝓞 F) (𝓞 L) x) = red x := by
  let residueExtensionBaseField : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let residueExtensionTopField : Field (𝓞 L ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hdim : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal P.asIdeal]
    exact hf
  have hbij : Function.Bijective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal)) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim
  let e : (𝓞 F ⧸ v.asIdeal) ≃+* (𝓞 L ⧸ P.asIdeal) :=
    RingEquiv.ofBijective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P.asIdeal)) hbij
  let b : (𝓞 F ⧸ v.asIdeal) ≃+* k :=
    (Ideal.quotEquivOfEq hker.symm).trans (red.quotientKerEquivOfSurjective hsurj)
  let E : (𝓞 L ⧸ P.asIdeal) ≃+* k := e.symm.trans b
  let redL : 𝓞 L →+* k := E.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)
  refine ⟨redL, E.surjective.comp Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · ext x
    change E (Ideal.Quotient.mk P.asIdeal x) = 0 ↔ x ∈ P.asIdeal
    constructor
    · intro hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply E.injective
      simpa only [map_zero] using hx
    · intro hx
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro x
    change E (Ideal.Quotient.mk P.asIdeal (algebraMap (𝓞 F) (𝓞 L) x)) = red x
    rw [← Ideal.Quotient.algebraMap_mk_of_liesOver P.asIdeal v.asIdeal x]
    change b (e.symm (e (Ideal.Quotient.mk v.asIdeal x))) = red x
    rw [e.symm_apply_apply]
    change red.quotientKerEquivOfSurjective hsurj
      (Ideal.quotEquivOfEq hker.symm (Ideal.Quotient.mk v.asIdeal x)) = red x
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

end Catalan.Thaine
end
end


-- Catalan.Thaine.LocalAction
section
noncomputable section
namespace Catalan.Thaine

lemma exists_localized_action_and_residue
    (R k : Type*) [CommRing R] [Field k] (P : Ideal R) [P.IsPrime]
    (tau : R ≃+* R) (hpres : ∀ x : R, tau x ∈ P ↔ x ∈ P)
    (red : R →+* k) (hker : RingHom.ker red = P)
    (hinertia : ∀ x : R, red (tau x) = red x) :
    ∃ (tauLoc : Localization.AtPrime P ≃+* Localization.AtPrime P)
      (redLoc : Localization.AtPrime P →+* k),
      (∀ x : R, tauLoc (algebraMap R (Localization.AtPrime P) x) =
        algebraMap R (Localization.AtPrime P) (tau x)) ∧
      (∀ x : R, redLoc (algebraMap R (Localization.AtPrime P) x) = red x) ∧
      ∀ y : Localization.AtPrime P, redLoc (tauLoc y) = redLoc y := by
  have hPP : P = P.comap tau.toRingHom := by
    ext x
    exact (hpres x).symm
  let tauLoc : Localization.AtPrime P ≃+* Localization.AtPrime P :=
    Localization.localRingEquiv P P tau hPP
  have hden : ∀ y : P.primeCompl, IsUnit (red y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro hy
    apply y.property
    exact hker.le (show (y : R) ∈ RingHom.ker red from hy)
  let redLoc : Localization.AtPrime P →+* k :=
    IsLocalization.lift (S := Localization.AtPrime P) hden
  have htau (x : R) : tauLoc (algebraMap R (Localization.AtPrime P) x) =
      algebraMap R (Localization.AtPrime P) (tau x) :=
    Localization.localRingHom_to_map P P tau.toRingHom hPP x
  have hred (x : R) : redLoc (algebraMap R (Localization.AtPrime P) x) = red x :=
    IsLocalization.lift_eq hden x
  have hcomp : redLoc.comp tauLoc.toRingHom = redLoc := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change redLoc (tauLoc (algebraMap R (Localization.AtPrime P) x)) =
      redLoc (algebraMap R (Localization.AtPrime P) x)
    rw [htau, hred, hred, hinertia]
  refine ⟨tauLoc, redLoc, htau, hred, ?_⟩
  intro y
  exact RingHom.congr_fun hcomp y

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormMultiplicity
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

private lemma distinct_maximal_multiplicity_zero
    {R : Type*} [CommRing R] (A B : Ideal R) [A.IsMaximal] [B.IsMaximal]
    (hne : A ≠ B) : multiplicity A B = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro hdiv
  exact hne (Ideal.IsMaximal.eq_of_le (inferInstance : B.IsMaximal)
    (inferInstance : A.IsMaximal).ne_top (Ideal.le_of_dvd hdiv)).symm

private lemma prime_multiplicity_relNorm_eq_finsum
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) :
    multiplicity v.asIdeal (Ideal.relNorm (𝓞 F) Q.asIdeal) =
      ∑ᶠ P : v.asIdeal.primesOver (𝓞 L),
        P.1.inertiaDeg (𝓞 F) * multiplicity P.1 Q.asIdeal := by
  classical
  let w : Ideal (𝓞 F) := Q.asIdeal.under (𝓞 F)
  have instNormPrimeUnderMax : w.IsMaximal := inferInstance
  have instNormPrimeUnderOver : Q.asIdeal.LiesOver w := inferInstance
  have hvprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot inferInstance
  have hwne : w ≠ (0 : Ideal (𝓞 F)) := Ideal.under_ne_bot (𝓞 F) Q.ne_bot
  have hnorm : Ideal.relNorm (𝓞 F) Q.asIdeal = w ^ Q.asIdeal.inertiaDeg (𝓞 F) :=
    Ideal.relNorm_eq_pow_of_isMaximal Q.asIdeal w
  by_cases hvw : v.asIdeal = w
  · have instNormPrimeOverV : Q.asIdeal.LiesOver v.asIdeal := ⟨hvw⟩
    let qv : v.asIdeal.primesOver (𝓞 L) := ⟨Q.asIdeal, inferInstance, instNormPrimeOverV⟩
    rw [hnorm, ← hvw, multiplicity_pow_self_of_prime hvprime]
    symm
    calc
      (∑ᶠ P : v.asIdeal.primesOver (𝓞 L),
          P.1.inertiaDeg (𝓞 F) * multiplicity P.1 Q.asIdeal) =
          qv.1.inertiaDeg (𝓞 F) * multiplicity qv.1 Q.asIdeal := by
        apply finsum_eq_single _ qv
        intro P hP
        have instNormPrimeOtherMax : P.1.IsMaximal :=
          Ideal.IsMaximal.of_liesOver_isMaximal P.1 v.asIdeal
        have hPQ : P.1 ≠ Q.asIdeal := by
          intro h
          apply hP
          exact Subtype.ext h
        rw [distinct_maximal_multiplicity_zero P.1 Q.asIdeal hPQ, mul_zero]
      _ = Q.asIdeal.inertiaDeg (𝓞 F) := by
        have hself : FiniteMultiplicity Q.asIdeal Q.asIdeal :=
          FiniteMultiplicity.of_prime_left
            (Ideal.prime_of_isPrime Q.ne_bot inferInstance) Q.ne_bot
        rw [multiplicity_self hself, mul_one]
  · have hfin : FiniteMultiplicity v.asIdeal w := FiniteMultiplicity.of_prime_left hvprime hwne
    rw [hnorm, hfin.multiplicity_pow hvprime, distinct_maximal_multiplicity_zero v.asIdeal w hvw,
      mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro P
    have instNormPrimeAwayMax : P.1.IsMaximal :=
      Ideal.IsMaximal.of_liesOver_isMaximal P.1 v.asIdeal
    have hPQ : P.1 ≠ Q.asIdeal := by
      intro h
      apply hvw
      exact (Ideal.over_def P.1 v.asIdeal).trans (congrArg (Ideal.under (𝓞 F)) h)
    rw [distinct_maximal_multiplicity_zero P.1 Q.asIdeal hPQ, mul_zero]

lemma multiplicity_relNorm_eq_finsum
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L]
    (I : Ideal (𝓞 L)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) :
    multiplicity v.asIdeal (Ideal.relNorm (𝓞 F) I) =
      ∑ᶠ Q : v.asIdeal.primesOver (𝓞 L),
        Q.1.inertiaDeg (𝓞 F) * multiplicity Q.1 I := by
  classical
  let instNormMultiplicityFiberFintype : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  have hvprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot inferInstance
  have hPprime (P : v.asIdeal.primesOver (𝓞 L)) : Prime P.1 :=
    Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver v.ne_bot P.2) inferInstance
  have hnormne (J : Ideal (𝓞 L)) (hJ : J ≠ 0) : Ideal.relNorm (𝓞 F) J ≠ 0 := by
    intro h
    exact hJ (Ideal.relNorm_eq_bot_iff.mp h)
  rw [finsum_eq_sum_of_fintype]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ J hunit =>
    have hJone : J = 1 := isUnit_iff_eq_one.mp hunit
    subst J
    rw [map_one, multiplicity_one_right]
    symm
    apply Finset.sum_eq_zero
    intro P hP
    rw [multiplicity_one_right, mul_zero]
  | h₃ J Q hJ hQ IH =>
    have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
    let q : HeightOneSpectrum (𝓞 L) := ⟨Q, hQprime, hQ.ne_zero⟩
    have hprime := prime_multiplicity_relNorm_eq_finsum F L q v
    simp only [finsum_eq_sum_of_fintype] at hprime
    have hfinNorm : FiniteMultiplicity v.asIdeal
        (Ideal.relNorm (𝓞 F) Q * Ideal.relNorm (𝓞 F) J) :=
      FiniteMultiplicity.of_prime_left hvprime (mul_ne_zero (hnormne Q hQ.ne_zero) (hnormne J hJ))
    rw [map_mul, multiplicity_mul hvprime hfinNorm, hprime, IH hJ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    rw [multiplicity_mul (hPprime P)
      (FiniteMultiplicity.of_prime_left (hPprime P) (mul_ne_zero hQ.ne_zero hJ)), mul_add]

end Catalan.Thaine
end
end


-- Catalan.Density.ResidueMap
section
noncomputable section
namespace Catalan.A3

lemma exists_residueHom_to_zmod
    (R : Type*) [CommRing R] (I : Ideal R) (ell : ℕ) (hell : ell.Prime)
    (hcard : Nat.card (R ⧸ I) = ell) :
    ∃ rho : R →+* ZMod ell, Function.Surjective rho ∧ RingHom.ker rho = I := by
  have hcard0 : Nat.card (R ⧸ I) ≠ 0 := by
    rw [hcard]
    exact hell.ne_zero
  let instFiniteQuotient : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero hcard0
  let instFintypeQuotient : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  have hFcard : Fintype.card (R ⧸ I) = ell := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let e : ZMod ell ≃+* (R ⧸ I) :=
    ZMod.ringEquivOfPrime (R ⧸ I) hell hFcard
  let rho : R →+* ZMod ell := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  refine ⟨rho, ?_, ?_⟩
  · intro z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e z)
    refine ⟨r, ?_⟩
    change e.symm (Ideal.Quotient.mk I r) = z
    rw [hr]
    exact e.symm_apply_apply z
  · apply le_antisymm
    · intro r hr
      change rho r = 0 at hr
      have hzero : Ideal.Quotient.mk I r = 0 := by
        apply e.symm.injective
        change e.symm.toRingHom (Ideal.Quotient.mk I r) = e.symm.toRingHom 0
        simpa only [rho, RingHom.coe_comp, Function.comp_apply, map_zero] using hr
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
    · intro r hr
      change rho r = 0
      change e.symm (Ideal.Quotient.mk I r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact e.symm.map_zero

end Catalan.A3
end
end


-- Catalan.Thaine.ResidueExponent
section
noncomputable section
namespace Catalan.Residue
open UnitQuotient
variable {B : Type*} [CommGroup B] (q : ℕ)

lemma coordinate_zpow
    (e : PowerQuotient B q ≃ₗ[ZMod q] ZMod q) (s : B)
    (hs : e (powerClass q s) = 1) (m : ℤ) :
    e (powerClass q (s ^ m)) = (m : ZMod q) := by
  have hpow : powerClass q (s ^ m) = m • powerClass q s :=
    (QuotientGroup.mk' (qPowers B q)).toAdditive.map_zsmul m (Additive.ofMul s)
  rw [hpow, map_zsmul, hs, zsmul_eq_mul, mul_one]

lemma coordinate_eq_iff_power_error
    (e : PowerQuotient B q ≃ₗ[ZMod q] ZMod q) (s : B)
    (hs : e (powerClass q s) = 1) (x : B) (m : ℤ) :
    e (powerClass q x) = (m : ZMod q) ↔ ∃ w : B, x = s ^ m * w ^ q := by
  constructor
  · intro hx
    have heq : powerClass q x = powerClass q (s ^ m) :=
      e.injective (hx.trans (coordinate_zpow q e s hs m).symm)
    change (QuotientGroup.mk x : B ⧸ qPowers B q) = QuotientGroup.mk (s ^ m) at heq
    obtain ⟨w, hw⟩ : ∃ w : B, w ^ q = x / s ^ m :=
      QuotientGroup.eq_iff_div_mem.mp heq
    exact ⟨w, by rw [hw]; simp⟩
  · rintro ⟨w, hw⟩
    have heq : (QuotientGroup.mk x : B ⧸ qPowers B q) = QuotientGroup.mk (s ^ m) :=
      QuotientGroup.eq_iff_div_mem.mpr ⟨w, by rw [hw]; simp⟩
    have hclass : powerClass q x = powerClass q (s ^ m) := heq
    rw [hclass, coordinate_zpow q e s hs m]

end Catalan.Residue
end
end


-- Catalan.Thaine.OrbitReindex
section
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

lemma finsum_reindex_subtype_equiv
    (X G V : Type*) [Fintype G] [AddCommMonoid V]
    (E : X → Prop) (e : G ≃ {x : X // E x}) (f : X → V)
    (hzero : ∀ x, ¬ E x → f x = 0) :
    (∑ᶠ x, f x) = ∑ g : G, f (e g).val := by
  classical
  let t : Finset X := Finset.univ.image (fun g : G => (e g).val)
  have hs : Function.support f ⊆ t := by
    intro x hx
    have hEx : E x := by
      by_contra h
      exact hx (hzero x h)
    obtain ⟨g, hg⟩ := e.surjective ⟨x, hEx⟩
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, congrArg Subtype.val hg⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  dsimp only [t]
  rw [Finset.sum_image]
  intro g _ h _ heq
  exact e.injective (Subtype.ext heq)

def groupAlgebraOfFunction
    (k G : Type*) [CommSemiring k] [Monoid G] [Fintype G] (f : G → k) :
    MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g (f g)

lemma groupAlgebraOfFunction_coeff
    (k G : Type*) [CommSemiring k] [Monoid G] [Fintype G] (f : G → k) (g : G) :
    (groupAlgebraOfFunction k G f).coeff g = f g := by
  classical
  simp [groupAlgebraOfFunction, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma groupAlgebraOfFunction_action
    (k G V : Type*) [CommSemiring k] [Monoid G] [Fintype G]
    [AddCommMonoid V] [Module k V]
    (rho : Representation k G V) (f : G → k) (v : V) :
    rho.asAlgebraHom (groupAlgebraOfFunction k G f) v = ∑ g : G, f g • rho g v := by
  simp only [groupAlgebraOfFunction, map_sum, Representation.asAlgebraHom_single,
    LinearMap.sum_apply, LinearMap.smul_apply]

end Catalan.Thaine
end
end


-- Catalan.Thaine.FrobeniusPower
section
noncomputable section
namespace Catalan.Thaine

lemma exists_large_frobenius_fixed_power
    (R : Type*) [CommRing R] [Finite R] [IsReduced R]
    (q : ℕ) [Fact q.Prime] [CharP R q] (x : R) (B : ℕ) :
    ∃ m : ℕ, B ≤ q ^ m ∧ x ^ (q ^ m) = x := by
  have instExpChar : ExpChar R q := by infer_instance
  have instPerfectRing : PerfectRing R q := PerfectRing.ofFiniteOfIsReduced q R
  have hperiodic : x ∈ Function.periodicPts (frobenius R q) :=
    Function.Injective.mem_periodicPts (PerfectRing.bijective_frobenius.1) x
  obtain ⟨r, hr, hfix⟩ := Function.mem_periodicPts.mp hperiodic
  let m : ℕ := r * B
  have hqge : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hpow_bound : ∀ n : ℕ, n + 1 ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 2 ≤ 2 * (n + 1) := by omega
          _ ≤ q * (n + 1) := Nat.mul_le_mul_right (n + 1) hqge
          _ ≤ q * q ^ n := Nat.mul_le_mul_left q ih
          _ = q ^ n * q := Nat.mul_comm _ _
          _ = q ^ (n + 1) := by rw [pow_succ]
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hB_le_m : B ≤ m := by
    dsimp [m]
    calc
      B = 1 * B := by simp
      _ ≤ r * B := Nat.mul_le_mul_right B hr1
  have hB_le_qm : B ≤ q ^ m := by
    exact hB_le_m.trans (Nat.le_succ m |>.trans (hpow_bound m))
  have hfix_m : Function.IsPeriodicPt (frobenius R q) m x := by
    dsimp [m]
    exact hfix.mul_const B
  have hpow : x ^ (q ^ m) = x := by
    have hiterate : ((frobenius R q)^[m]) x = x := hfix_m
    simpa only [iterate_frobenius] using hiterate
  exact ⟨m, hB_le_qm, hpow⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralQuadraticNorm
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance quadraticNormCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

private lemma quadratic_auxiliary_primitive
    (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (auxiliaryRoot p p) p := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
  exact A3.primitiveRoot_spec p (Fact.out : p.Prime).pos

private lemma quadratic_iota_auxiliary
    (p : ℕ) [Fact p.Prime] :
    ι p (A3.Bsub p p) (auxiliaryRoot p p) = (auxiliaryRoot p p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have quadraticRootNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hroot := quadratic_auxiliary_primitive p
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p (A3.Bsub p p)
    (ι p (A3.Bsub p p)) hroot.pow_eq_one
  have hval : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    simp only [Units.val_neg, Units.val_one, ZMod.val_neg_of_ne_zero, ZMod.val_one]
  simp only [ι, σ, MulEquiv.apply_symm_apply, hval] at h
  calc
    ι p (A3.Bsub p p) (auxiliaryRoot p p) = auxiliaryRoot p p ^ (p - 1) := h
    _ = (auxiliaryRoot p p)⁻¹ := by
      apply mul_right_cancel₀ (hroot.ne_zero hp.ne_zero)
      rw [inv_mul_cancel₀ (hroot.ne_zero hp.ne_zero), ← pow_succ,
        Nat.sub_add_cancel hp.one_le, hroot.pow_eq_one]

lemma literal_full_real_finrank
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Module.finrank (A3.F p) (A3.Bsub p p) = 2 := by
  have hp : p.Prime := Fact.out
  have quadraticFinrankNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hfull : Module.finrank ℚ (A3.Bsub p p) = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank p, Nat.totient_prime hp]
  have hreal := A3.finrank_F p hp hp2
  have hpos : 0 < Module.finrank ℚ (A3.F p) := Module.finrank_pos
  have htower := Module.finrank_mul_finrank ℚ (A3.F p) (A3.Bsub p p)
  rw [hreal, hfull] at htower
  rw [hreal] at hpos
  have heven : (p - 1) / 2 * 2 = p - 1 := by
    obtain ⟨r, hr⟩ := hp.even_sub_one hp2
    omega
  exact mul_left_cancel₀ hpos.ne' (htower.trans heven.symm)

lemma literal_iota_fixes_real
    (p : ℕ) [Fact p.Prime] (x : A3.F p) :
    ι p (A3.Bsub p p) (algebraMap (A3.F p) (A3.Bsub p p) x) =
      algebraMap (A3.F p) (A3.Bsub p p) x := by
  let i : A3.F p →ₐ[ℚ] A3.Bsub p p := IsScalarTower.toAlgHom ℚ (A3.F p) (A3.Bsub p p)
  have heq : (ι p (A3.Bsub p p)).toAlgHom.comp i = i := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    obtain rfl : z = A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹ := by simpa using hz
    change ι p (A3.Bsub p p) (auxiliaryRoot p p + (auxiliaryRoot p p)⁻¹) =
      auxiliaryRoot p p + (auxiliaryRoot p p)⁻¹
    rw [map_add, map_inv₀, quadratic_iota_auxiliary, inv_inv, add_comm]
  exact DFunLike.congr_fun heq x

private def quadraticRelativeIota (p : ℕ) [Fact p.Prime] :
    A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p :=
  AlgEquiv.ofRingEquiv (f := (ι p (A3.Bsub p p)).toRingEquiv) (literal_iota_fixes_real p)

private lemma quadraticRelativeIota_ne_one
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : quadraticRelativeIota p ≠ 1 := by
  intro heq
  have hp : p.Prime := Fact.out
  have hroot := quadratic_auxiliary_primitive p
  have hfix : ι p (A3.Bsub p p) (auxiliaryRoot p p) = auxiliaryRoot p p :=
    congrArg (fun tau : A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p => tau (auxiliaryRoot p p)) heq
  have hinv : auxiliaryRoot p p = (auxiliaryRoot p p)⁻¹ :=
    hfix.symm.trans (quadratic_iota_auxiliary p)
  have hpow : auxiliaryRoot p p ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 1 [hinv]
    exact inv_mul_cancel₀ (hroot.ne_zero hp.ne_zero)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) (hroot.dvd_of_pow_eq_one 2 hpow)
  exact hp2 (Nat.le_antisymm hle hp.two_le)

lemma literal_norm_eq_mul_iota
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : A3.Bsub p p) :
    algebraMap (A3.F p) (A3.Bsub p p) (Algebra.norm (A3.F p) x) =
      x * ι p (A3.Bsub p p) x := by
  classical
  have quadraticNormRelativeGalois : IsGalois (A3.F p) (A3.Bsub p p) :=
    A3.isGalois_Bsub p p (Fact.out : p.Prime).pos
  let tau := quadraticRelativeIota p
  have htau : tau ≠ 1 := quadraticRelativeIota_ne_one p hp2
  have hcard : Nat.card (A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, literal_full_real_finrank p hp2]
  obtain ⟨rho, _, huniq⟩ := (Nat.card_eq_two_iff'
    (1 : A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p)).mp hcard
  have hcases (g : A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p) : g = 1 ∨ g = tau := by
    by_cases hg : g = 1
    · exact Or.inl hg
    · exact Or.inr ((huniq g hg).trans (huniq tau htau).symm)
  have huniv : (Finset.univ : Finset (A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p)) = {1, tau} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcases g
  rw [Algebra.norm_eq_prod_automorphisms, huniv,
    Finset.prod_insert (by simpa only [Finset.mem_singleton] using htau.symm), Finset.prod_singleton]
  rfl

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralLambdaIdeal
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance normLambdaCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

lemma literal_lambda_norm_ideal
    (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    ∃ l : 𝓞 (A3.F p), ∃ I : Ideal (𝓞 (A3.F p)),
      (l : A3.F p) = (literalLambdaNorm p x hp2 : A3.F p) ∧ Ideal.span {l} = I ^ q := by
  obtain ⟨l, I, hl, hI⟩ :=
    Catalan.lambda_ideal_pow p q (Fact.out : p.Prime) hq hp2 hq2 x y hx hy h
      (A3.Bsub p p)
  let lnorm : 𝓞 (A3.F p) :=
    Algebra.intNorm (𝓞 (A3.F p)) (𝓞 (A3.Bsub p p)) l
  have hnorm_value : (lnorm : A3.F p) =
      (literalLambdaNorm p x hp2 : A3.F p) := by
    change algebraMap (𝓞 (A3.F p)) (A3.F p)
      (Algebra.intNorm (𝓞 (A3.F p)) (𝓞 (A3.Bsub p p)) l) = _
    rw [Algebra.algebraMap_intNorm (A := 𝓞 (A3.F p)) (B := 𝓞 (A3.Bsub p p))
      (K := A3.F p) (L := A3.Bsub p p), literalLambdaNorm_apply]
    congr 1
  have hnorm_span : Ideal.relNorm (𝓞 (A3.F p)) (Ideal.span {l}) =
      Ideal.span {lnorm} := by
    rw [Ideal.relNorm_singleton]
  refine ⟨lnorm, Ideal.relNorm (𝓞 (A3.F p)) I, hnorm_value, ?_⟩
  calc
    Ideal.span {lnorm} = Ideal.relNorm (𝓞 (A3.F p)) (Ideal.span {l}) := hnorm_span.symm
    _ = (Ideal.relNorm (𝓞 (A3.F p)) I) ^ q := by rw [hI, map_pow]

lemma literal_lambda_norm_principal_power
    (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    ∃ J : FracIdealUnit (A3.F p),
      principalIdeal (A3.F p) (literalLambdaNorm p x hp2) = J ^ q := by
  obtain ⟨l, I, hcoe, hI⟩ := literal_lambda_norm_ideal p q hq hp2 hq2 x y hx hy h
  have hl0 : l ≠ 0 := by
    intro hz
    have hzero : (literalLambdaNorm p x hp2 : A3.F p) = 0 := by
      rw [← hcoe, hz]
      rfl
    exact (literalLambdaNorm p x hp2).ne_zero hzero
  have hspan0 : Ideal.span {l} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.bot_pow hq.ne_zero] at hI
    exact hspan0 hI
  let J : FracIdealUnit (A3.F p) := idealUnit (A3.F p) I hI0
  have hspan_principal :
      idealUnit (A3.F p) (Ideal.span {l}) hspan0 =
        principalIdeal (A3.F p) (literalLambdaNorm p x hp2) :=
    idealUnit_span_eq_principalIdeal l (literalLambdaNorm p x hp2) hcoe.symm hspan0
  refine ⟨J, ?_⟩
  rw [← hspan_principal]
  apply Units.ext
  simp only [coe_idealUnit, Units.val_pow_eq_pow_val, J]
  rw [hI]
  exact (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 (A3.F p))) (A3.F p)).map_pow I q

end Catalan.Thaine
end
end


-- Catalan.Classical.Euler.QuarticTwo
section
namespace Catalan.Euler

lemma quartic_pell_two (x y : ℤ) (h : x ^ 4 - 2 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0 := by
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hxodd : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hx4even : Even (x ^ 4) := by
      have he := Even.mul_left hxe (x ^ 3)
      simpa only [← pow_succ] using he
    have hxp : x ^ 4 = 1 + 2 * y ^ 2 := by linarith
    have h2even : Even (2 * y ^ 2) := by
      exact Even.mul_right (show Even (2 : ℤ) by norm_num) (y ^ 2)
    have hx4odd : Odd (x ^ 4) := by
      rw [hxp]
      simpa only [add_comm] using h2even.add_one
    exact odd_not_even (x ^ 4) hx4odd hx4even
  obtain ⟨m, hm⟩ := hxodd
  let k : ℤ := m * (m + 1)
  have hk : 0 ≤ k := by
    dsimp [k]
    by_cases hm0 : 0 ≤ m
    · exact mul_nonneg hm0 (by omega)
    · have hmle : m ≤ 0 := by omega
      have hm1le : m + 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos hmle hm1le
  have hx2 : x ^ 2 = 1 + 4 * k := by
    dsimp [k]
    rw [hm]
    ring
  have hx4 : x ^ 4 = (1 + 4 * k) ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  have hsq : (4 * k) * (2 * k + 1) = y ^ 2 := by
    nlinarith [h, hx4]
  have hgcd : (4 * k).gcd (2 * k + 1) = 1 := by
    rw [Int.gcd_eq_one_iff]
    intro c hc1 hc2
    have hc_two : c ∣ 2 := by
      have htmp := dvd_sub (dvd_mul_of_dvd_right hc2 2) hc1
      have htmp' : c ∣ (2 * (2 * k + 1) - 4 * k) := htmp
      convert htmp' using 1
      ring
    have htmp := dvd_sub hc2 (dvd_mul_of_dvd_right hc_two k)
    have htmp' : c ∣ ((2 * k + 1) - k * 2) := htmp
    convert htmp' using 1
    ring
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hgcd hsq
  · have h4k : 4 * k = a ^ 2 := ha
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    ·
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith

    ·
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith
  · have h4k_nonneg : 0 ≤ 4 * k := by positivity
    have ha0 : a = 0 := by nlinarith [ha, sq_nonneg a]
    have h4k : 4 * k = a ^ 2 := by nlinarith [ha, ha0]
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    ·
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith

    ·
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith

end Catalan.Euler
end


-- Catalan.Thaine.PlusAugmentationLift
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance plusCircularLiftGalComm
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : CommGroup (G p K) := UnitModule.cyclotomicGalCommGroup p K

lemma exists_plus_topAnn_lift
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]
    (Theta : R p K)
    (hTheta : Runge.reduceFull p K q Theta ∈
      UnitModule.plusAugIdeal p K q * UnitModule.topUnitAnn p K q) :
    ∃ E : R p K,
      Runge.reduceFull p K q E ∈ UnitModule.topUnitAnn p K q ∧
      (q : ℤ) ∣ weight p K E ∧
      Runge.reduceFull p K q ((1 + MonoidAlgebra.single (ι p K) 1) * E) =
        Runge.reduceFull p K q Theta := by
  classical
  let N := UnitReduction.groupNorm (ZMod q) (G p K)
  let J : Ideal (MonoidAlgebra (ZMod q) (G p K)) := (Ideal.span ({N} : Set _)).annihilator
  change Runge.reduceFull p K q Theta ∈
    (Ideal.span ({1 + MonoidAlgebra.single (ι p K) 1} : Set _) * J) *
      UnitModule.topUnitAnn p K q at hTheta
  rw [mul_assoc] at hTheta
  obtain ⟨e, he, hpe⟩ := Ideal.mem_span_singleton_mul.mp hTheta
  have heJ : e ∈ J := (Ideal.mul_le_inf he).1
  have heI : e ∈ UnitModule.topUnitAnn p K q := (Ideal.mul_le_inf he).2
  obtain ⟨E, hE⟩ := Runge.reduceFull_surjective p K q e
  refine ⟨E, hE.symm ▸ heI, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (weight p K E) q).mp
    have hEN : Runge.reduceFull p K q E * N = 0 := by
      rw [hE]
      simpa only [smul_eq_mul] using (Submodule.mem_annihilator_span_singleton N e).mp heJ
    let plusCircularLiftGalFintype : Fintype (G p K) := Fintype.ofFinite _
    have hNcoeff (g : G p K) : N.coeff g = 1 := by
      simp [N, UnitReduction.groupNorm, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hc := congrArg (fun V : MonoidAlgebra (ZMod q) (G p K) => V.coeff 1) hEN
    rw [MonoidAlgebra.coeff_mul_apply_left] at hc
    simp only [hNcoeff, mul_one, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hs : (∑ g : G p K, (Runge.reduceFull p K q E).coeff g) = 0 :=
      (Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)).symm.trans hc
    rw [weight_eq_sum, Int.cast_sum]
    simpa only [Runge.reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom] using hs
  · rw [map_mul, hE]
    have hP : Runge.reduceFull p K q (1 + MonoidAlgebra.single (ι p K) 1) =
        1 + MonoidAlgebra.single (ι p K) (1 : ZMod q) := by
      simp only [map_add, map_one, Runge.reduceFull, MonoidAlgebra.mapRingHom_single]
    rw [hP]
    exact hpe

end Catalan.Thaine
end
end


-- Catalan.Classical.Euler.NegativePell
section
namespace Catalan.Euler

lemma negative_pell_two_param (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2 * x ^ 2 - y ^ 2 = 1) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 2 * b ^ 2 = 1 ∧
      (x = 2 * a ^ 2 - 1 + 2 * a * b ∨
       x = 2 * a ^ 2 - 1 - 2 * a * b) := by
  have hxpos : 0 < x := by nlinarith [sq_nonneg y]
  have hyodd : Odd y := by
    apply Int.odd_iff.mpr
    have hmod := congrArg (fun z : ℤ => z % 2) h
    have hcases : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hcases with heven | hodd
    · norm_num [pow_two, Int.sub_emod, Int.mul_emod, heven] at hmod
    · exact hodd
  obtain ⟨t, ht⟩ := hyodd
  have ht0 : 0 ≤ t := by omega
  have htriple : PythagoreanTriple t (t + 1) x := by
    change t * t + (t + 1) * (t + 1) = x * x
    rw [ht] at h
    nlinarith
  have hcop : Int.gcd t (t + 1) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨-1, 1, by ring⟩
  obtain ⟨m, n, hlegs, hsum, _, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨htriple, hcop⟩
  have hsum' : x = m ^ 2 + n ^ 2 := by
    rcases hsum with hsum | hsum
    · exact hsum
    · nlinarith [sq_nonneg m, sq_nonneg n]
  have hprod0 : 0 ≤ 2 * m * n := by
    rcases hlegs with hlegs | hlegs <;> omega
  have hprod : 2 * |m| * |n| = 2 * m * n := by
    calc
      2 * |m| * |n| = |2 * m * n| := by simp only [abs_mul]; norm_num
      _ = 2 * m * n := abs_of_nonneg hprod0
  have hsq : n ^ 2 ≤ m ^ 2 := by
    rcases hlegs with hlegs | hlegs <;> omega
  have habs : |n| ≤ |m| := sq_le_sq.mp hsq
  have hsumAbs : x = |m| ^ 2 + |n| ^ 2 := by simpa only [sq_abs] using hsum'
  rcases hlegs with hlegs | hlegs
  · have hdiff : 2 * |m| * |n| - (|m| ^ 2 - |n| ^ 2) = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| + |n|, |m|, by positivity, abs_nonneg _, ?_, Or.inr ?_⟩
    · nlinarith
    · nlinarith
  · have hdiff : (|m| ^ 2 - |n| ^ 2) - 2 * |m| * |n| = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| - |n|, |n|, sub_nonneg.mpr habs, abs_nonneg _, ?_, Or.inl ?_⟩
    · nlinarith
    · nlinarith

end Catalan.Euler
end


-- Catalan.Thaine.SymmetrizedCongruence
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def symmetrizedRootFactor
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (x : ℤ) : 𝓞 K :=
  ((x : 𝓞 K) - A1e.zetaInteger p K) *
    integerAut K (ι p K) ((x : 𝓞 K) - A1e.zetaInteger p K)

lemma symmetrizedRootFactor_coe
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (x : ℤ) (hp2 : p ≠ 2) :
    (symmetrizedRootFactor p K x : K) =
      (upow p K (xmζ p K x hp2) (1 + MonoidAlgebra.single (ι p K) 1) : K) := by
  let u : Kˣ := xmζ p K x hp2
  have hu : (u : K) = (x : K) - ζ p K := rfl
  have hzcoe : algebraMap (𝓞 K) K (A1e.zetaInteger p K) = ζ p K := rfl
  have hfield : (symmetrizedRootFactor p K x : K) =
      (u : K) * ι p K (u : K) := by
    simp [symmetrizedRootFactor, Catalan.integerAut,
      RingOfIntegers.mapRingEquiv_apply, u, xmζ, map_sub, map_intCast,
      hzcoe, A1e.iota_apply_zeta]
  have hupow_one : upow p K u (1 : R p K) = u := by
    change upow p K u (MonoidAlgebra.single (1 : G p K) (1 : ℤ)) = u
    simp only [upow_single, A1e.actUnit_one, zpow_one]
  have hupow : upow p K u (1 + MonoidAlgebra.single (ι p K) 1) =
      u * actUnit p K (ι p K) u := by
    rw [upow_add, hupow_one, upow_single, zpow_one]
  calc
    (symmetrizedRootFactor p K x : K) =
        ((u * actUnit p K (ι p K) u : Kˣ) : K) := by
      rw [hfield]
      rfl
    _ = (upow p K u (1 + MonoidAlgebra.single (ι p K) 1) : K) := by
      rw [hupow]
    _ = _ := rfl

lemma symmetrizedRootFactor_congruent_one
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (x : ℤ) (hx : (q : ℤ) ^ 2 ∣ x) (g : G p K) :
    (q : 𝓞 K) ^ 2 ∣ integerAut K g (symmetrizedRootFactor p K x) - 1 := by
  let z : 𝓞 K := A1e.zetaInteger p K
  let zbar : 𝓞 K := integerAut K (ι p K) z
  have hzK : (z : K) = ζ p K := rfl
  have hzbarK : (zbar : K) = ι p K (z : K) := by
    simp [zbar, Catalan.integerAut, RingOfIntegers.mapRingEquiv_apply]
  have htrans : integerAut K (ι p K) ((x : 𝓞 K) - z) =
      (x : 𝓞 K) - zbar := by
    apply RingOfIntegers.coe_injective
    change ι p K ((x : K) - (z : K)) = (x : K) - (zbar : K)
    simp only [map_sub, map_intCast, hzbarK]
  have hzprod : z * zbar = 1 := by
    apply RingOfIntegers.coe_injective
    change (z : K) * (zbar : K) = 1
    rw [hzbarK, hzK, A1e.iota_apply_zeta]
    exact mul_inv_cancel₀ ((ζ_spec p K).ne_zero (Fact.out : p.Prime).ne_zero)
  have hfactor : symmetrizedRootFactor p K x - 1 =
      (x : 𝓞 K) * ((x : 𝓞 K) - z - zbar) := by
    change ((x : 𝓞 K) - z) * integerAut K (ι p K) ((x : 𝓞 K) - z) - 1 = _
    rw [htrans]
    calc
      _ = ((x : 𝓞 K) - z) * ((x : 𝓞 K) - zbar) - z * zbar := by rw [hzprod]
      _ = (x : 𝓞 K) * ((x : 𝓞 K) - z - zbar) := by ring
  have hxO : (q : 𝓞 K) ^ 2 ∣ (x : 𝓞 K) :=
    by simpa using map_dvd (Int.castRingHom (𝓞 K)) hx
  have hbase : (q : 𝓞 K) ^ 2 ∣ symmetrizedRootFactor p K x - 1 := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left hxO _
  have hmap := map_dvd (integerAut K g).toRingHom hbase
  change integerAut K g ((q : 𝓞 K) ^ 2) ∣
    integerAut K g (symmetrizedRootFactor p K x - 1) at hmap
  simpa only [map_pow, map_natCast, map_sub, map_one] using hmap

lemma symmetrizedRootFactor_congruent_one_of_solution
    (p q : ℕ) [Fact p.Prime] (hq : q.Prime)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (g : G p K) :
    (q : 𝓞 K) ^ 2 ∣ integerAut K g (symmetrizedRootFactor p K x) - 1 := by
  have hsq : (q : ℤ) ^ 2 ∣ x :=
    A1e.super_cassels p q (Fact.out : p.Prime) hq hp2 hq2 x y hx hy h
  exact symmetrizedRootFactor_congruent_one p q K x hsq g

end Catalan.Thaine
end
end


-- Catalan.Classical.Lebesgue.Binomial
section
namespace Catalan.Lebesgue
open scoped BigOperators

private def gaussianRe : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma gaussian_imag_pow_even (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * j) = (((-1 : ℤ) ^ j * v ^ (2 * j) : ℤ) : GaussianInt) := by
  have hsq : (⟨0, v⟩ : GaussianInt) ^ 2 = ((-v ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [pow_mul, hsq, ← Int.cast_pow]
  congr 1
  rw [neg_pow, pow_mul]

lemma gaussian_imag_pow_odd_re (v : ℤ) (j : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, gaussian_imag_pow_even]
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]

lemma gaussian_imag_pow_re (v : ℤ) (k : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ k).re =
      if Even k then (-1 : ℤ) ^ (k / 2) * v ^ k else 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := he
    have hk : k = 2 * j := by omega
    rw [hk, gaussian_imag_pow_even, if_pos (even_two_mul j)]
    have hd : 2 * j / 2 = j := by omega
    simp only [Zsqrtd.re_intCast, hd]
  · obtain ⟨j, hj⟩ := ho
    have hk : k = 2 * j + 1 := by omega
    rw [hk, gaussian_imag_pow_odd_re, if_neg (by
      intro hEven
      obtain ⟨t, ht⟩ := hEven
      omega : ¬Even (2 * j + 1))]

lemma gaussian_re_binomial (v : ℤ) (p : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ j ∈ Finset.range (p / 2 + 1), (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j) := by
  classical
  have hz : (⟨1, v⟩ : GaussianInt) = (⟨0, v⟩ : GaussianInt) + 1 := by ext <;> simp
  have hfull : ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ) := by
    change gaussianRe ((⟨1, v⟩ : GaussianInt) ^ p) = _
    rw [hz, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (((⟨0, v⟩ : GaussianInt) ^ k * (1 : GaussianInt) ^ (p - k) * (p.choose k : GaussianInt))).re = _
    simp
  rw [hfull]
  have hfiltered :
      (∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ)) =
      ∑ k ∈ (Finset.range (p + 1)).filter Even,
        (-1 : ℤ) ^ (k / 2) * v ^ k * (p.choose k : ℤ) := by
    simp only [Finset.sum_filter, gaussian_imag_pow_re, ite_mul, zero_mul]
  rw [hfiltered]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro i hi j hj hij
    omega
  · intro k hk
    obtain ⟨hklt, j, hj⟩ := Finset.mem_filter.mp hk
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_range] at hklt ⊢
      omega
    · omega
  · intro j _
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    ring

end Catalan.Lebesgue
end

