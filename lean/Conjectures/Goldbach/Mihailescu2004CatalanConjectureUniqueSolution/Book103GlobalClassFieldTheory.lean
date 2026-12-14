import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book098GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book100GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book101GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.PrimePowerKummerIndex
section
open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

theorem card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S)
    (hLarge :
      IdeleGroup.supportedAt
            (K := K)
            (S ∪ T :
              Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (SUnitGroup (K := K) (S ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup
              (K := K) n S T) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S T) =
      (n : ℕ) ^
        (2 * totalPlaceCard (K := K) S) := by
  rw [
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient
      (K := K) n S T hLarge,
    card_supportedIdeleQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S T hS]

theorem
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_sUnitKummerPrimeSet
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
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    let nUnit : Kˣ :=
      Units.mk0 ((n : ℕ) : K) hnK
    let S₀ :=
      (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
        chosenUnitFiniteSupport (K := K) nUnit
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E := by
  classical
  dsimp only
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  let S₀ :=
    (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
      chosenUnitFiniteSupport (K := K) nUnit
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S₀
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀).symm
  change
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hr :
      r ≤ totalPlaceCard (K := K) S' := by
    simpa only [S'] using
      galoisRank_le_totalPlaceCard_enlargedS
        (K := K) (Omega := Omega) E n hnOne hmu
        r eG S₀
  have hTcard :
      T.card =
        totalPlaceCard (K := K) S' - r := by
    simpa only [T, S', sUnitKummerPrimeCount] using
      sUnitKummerPrimeSet_card
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
  have hDoubleSub :
      2 * totalPlaceCard (K := K) S' - r =
        totalPlaceCard (K := K) S' +
          (totalPlaceCard (K := K) S' - r) := by
    rw [two_mul]
    exact Nat.add_sub_assoc hr _
  have hTotal :
      totalPlaceCard (K := K) (S' ∪ T) =
        2 * totalPlaceCard (K := K) S' - r := by
    change
      Fintype.card (InfinitePlace K) + (S' ∪ T).card =
        2 * totalPlaceCard (K := K) S' - r
    rw [Finset.card_union_of_disjoint hST, hTcard, hDoubleSub]
    unfold totalPlaceCard
    simp only [Nat.add_assoc]
  have hPrincipal :=
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowersInField_sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  dsimp only at hPrincipal
  change
    principalIdelePowerLocalUnitSubgroup
        (K := K) n S' T =
      sUnitNthPowersInField
        (K := K) n (S' ∪ T) at hPrincipal
  have hDen :
      sUnitPrincipalIdelePowerSubgroup
          (K := K) n S' T =
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) (S' ∪ T) →*
            SUnitGroup (K := K) (S' ∪ T)).range := by
    rw [sUnitPrincipalIdelePowerSubgroup, hPrincipal,
      sUnitNthPowersInField]
    exact
      Subgroup.comap_map_eq_self_of_injective
        (SUnitGroup
          (K := K) (S' ∪ T)).subtype_injective _
  have hLeft :
      Nat.card
          (SUnitGroup (K := K) (S' ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup
              (K := K) n S' T) =
        (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S' - r) := by
    rw [hDen,
      card_sUnit_nthPowerQuotient
        (K := K) (S' ∪ T) n hmu,
      hTotal]
  have hDiv :
      ∀ w : HeightOneSpectrum (𝓞 K),
        w.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          w ∈ S' := by
    intro w hwDvd
    have hnValLt :
        w.valuation K ((n : ℕ) : K) < 1 := by
      simpa using
        (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd
          (K := K) w ((n : ℕ) : 𝓞 K)).2 hwDvd
    have hwSupport :
        w ∈ chosenUnitFiniteSupport (K := K) nUnit := by
      by_contra hwNotSupport
      have hnUnitVal :
          w.valuation K (nUnit : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K)
          (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
            (mem_sUnitGroup_chosenUnitFiniteSupport
              (K := K) nUnit)
            w hwNotSupport
      have hnValEq :
          w.valuation K ((n : ℕ) : K) = 1 := by
        change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
        exact hnUnitVal
      exact (ne_of_lt hnValLt) hnValEq
    exact
      subset_enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
        (Finset.mem_union_right _ hwSupport)
  have hCanonical :
      (IdeleGroup.sufficientlyLargeFiniteSet (K := K) :
          Set (HeightOneSpectrum (𝓞 K))) ⊆
        (S₀ : Set (HeightOneSpectrum (𝓞 K))) := by
    intro w hw
    exact
      Finset.mem_union_left _
        (Finset.mem_union_right _ hw)
  have hS₀ :
      IdeleGroup.supportedAt
            (K := K) (S₀ : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [
      ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
        (K := K)]
    exact
      sup_le_sup
        (IdeleGroup.supportedAt_mono
          (K := K) hCanonical)
        le_rfl
  have hLargeS' :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
        (K := K) (L := E) n hmu S₀ hS₀
  have hLarge :
      IdeleGroup.supportedAt
            (K := K)
            (S' ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [← hLargeS']
    exact
      sup_le_sup
          (IdeleGroup.supportedAt_mono
            (K := K) (by
              intro w hw
              exact Or.inl hw))
        le_rfl
  have hProduct :=
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S' T hDiv hLarge
  rw [hLeft] at hProduct
  have hr2 :
      r ≤ 2 * totalPlaceCard (K := K) S' := by
    omega
  have hPow :
      (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S') =
        (n : ℕ) ^
            (2 * totalPlaceCard (K := K) S' - r) *
          (n : ℕ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr2]
  have hClassCard :
      Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        (n : ℕ) ^ r := by
    exact
      Nat.eq_of_mul_eq_mul_left
        (pow_pos n.pos
          (2 * totalPlaceCard (K := K) S' - r))
        (hProduct.trans hPow)
  calc
    Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        (n : ℕ) ^ r :=
      hClassCard
    _ = Nat.card Gal(E/K) := by
      symm
      rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
      simp
    _ = Module.finrank K E :=
      IsGalois.card_aut_eq_finrank K E

theorem
    ideleClassNorm_index_eq_finrank_primePowerKummer_intermediateField
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (eG :
      Gal(E/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ)))) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
      Module.finrank K E := by
  classical
  let _ : NumberField E :=
    NumberField.of_module_finite K E
  let eCyclic :
      Gal(E/K) ≃* Multiplicative (ZMod (n : ℕ)) :=
    eG.trans
      (MulEquiv.piUnique
        (fun _ : Fin 1 =>
          Multiplicative (ZMod (n : ℕ))))
  let : IsCyclic Gal(E/K) :=
    eCyclic.isCyclic.mpr inferInstance
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    ideleClassHerbrandSupport
      (K := K) (L := E)
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  let S₀ :=
    (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
      chosenUnitFiniteSupport (K := K) nUnit
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S₀
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn 1 eG S₀
  have hClassCard :=
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn 1 eG S
  dsimp only at hClassCard
  change
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E at hClassCard
  have hT :
      ∀ w, w ∈ T →
        FinitePlaceSplitsCompletely
          (K := K) (L := E) w := by
    intro w hw
    apply
      finitePlaceSplitsCompletely_of_mem_sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn 1 eG S₀ w
    simpa only [T] using hw
  have hAway :
      ∀ w, w ∉ S' ∪ T →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := E) w := by
    intro w hwAway
    apply
      GlobalClassFieldTheory.Cohomology.chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
    intro hwSupport
    have hwS : w ∈ S := by
      simpa only [S] using hwSupport
    have hwS₀ : w ∈ S₀ :=
      Finset.mem_union_left _
        (Finset.mem_union_left _ hwS)
    have hwS' : w ∈ S' :=
      subset_enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀ hwS₀
    exact hwAway (Finset.mem_union_left T hwS')
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal := by
    by_cases hnEven : Even (n : ℕ)
    · exact Or.inl hnEven
    · refine Or.inr ?_
      have hnNeTwo : (n : ℕ) ≠ 2 := by
        intro hnTwo
        apply hnEven
        rw [hnTwo]
        decide
      have hnLarge : 2 < (n : ℕ) := by
        omega
      obtain ⟨ζ, hζ⟩ := hmu
      have hζPrim : IsPrimitiveRoot ζ (n : ℕ) :=
        (mem_primitiveRoots n.pos).mp hζ
      have hRealZero :
          InfinitePlace.nrRealPlaces K = 0 :=
        InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
          hnLarge hζPrim
      intro w hwReal
      have hRealPos :
          0 < InfinitePlace.nrRealPlaces K :=
        Fintype.card_pos_iff.mpr ⟨⟨w, hwReal⟩⟩
      omega
  have hSub :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range :=
    ideleClassPowerLocalUnitSubgroup_le_ideleClassNorm_range
      (K := K) (L := E) n 1 eG S' T
      harch hT hAway
  have hPowerIndex :
      (ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T).index =
        Module.finrank K E := by
    rw [Subgroup.index_eq_card]
    change
      Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        Module.finrank K E
    exact hClassCard
  have hIndexDvd :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ∣
        (ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T).index :=
    Subgroup.index_dvd_of_le hSub
  have hDvd :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ∣
        Module.finrank K E := by
    simpa only [hPowerIndex] using hIndexDvd
  have hUpper :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ≤
        Module.finrank K E :=
    Nat.le_of_dvd Module.finrank_pos hDvd
  obtain ⟨sigma, hsigma⟩ :=
    IsCyclic.exists_generator (α := Gal(E/K))
  have hLower :
      Module.finrank K E ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index :=
    Cohomology.finrank_le_ideleClassNorm_index
      (K := K) (L := E) sigma hsigma
  exact le_antisymm hUpper hLower

theorem ideleClassNorm_index_eq_finrank_primePowerKummer
    {E : Type} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (eG :
      Gal(E/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ)))) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
      Module.finrank K E := by
  classical
  let : NumberField E :=
    NumberField.of_module_finite K E
  let i : E →ₐ[K] SeparableClosure K :=
    IsSepClosed.lift
  let R : IntermediateField K (SeparableClosure K) :=
    AlgHom.fieldRange i
  let e : E ≃ₐ[K] R :=
    AlgHom.equivFieldRange i
  let _ : FiniteDimensional K R :=
    e.toLinearEquiv.finiteDimensional
  let _ : IsGalois K R :=
    IsGalois.of_algEquiv e
  let _ : NumberField R :=
    NumberField.of_module_finite K R
  let _ : (RelativeIdeleGroup.principalSubgroup K R).Normal :=
    ⟨fun n hn g => by
      have hconj : g * n * g⁻¹ = n := by
        rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hconj]⟩
  let _ : Group (RelativeIdeleGroup.ClassGroup K R) :=
    QuotientGroup.Quotient.group
      (RelativeIdeleGroup.principalSubgroup K R)
  let eG' :
      Gal(R/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ))) :=
    (AlgEquiv.autCongr e).symm.trans eG
  have hR :=
    ideleClassNorm_index_eq_finrank_primePowerKummer_intermediateField
      (K := K) (Omega := SeparableClosure K) R n hmu
      p v hp hv hn eG'
  calc
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K R).range.index :=
      (ideleClassNorm_index_algEquiv
        (K := K) e).symm
    _ = Module.finrank K R := hR
    _ = Module.finrank K E :=
      e.toLinearEquiv.finrank_eq.symm

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.CyclicIdeleClassNormIndex
section
noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand

theorem herbrandH0_pow_card_eq_one
    {G A : Type}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]
    (q : HerbrandH0 G A) :
    q ^ Fintype.card G = 1 := by
  refine HerbrandH0.inductionOn
    (motive := fun q : HerbrandH0 G A =>
      q ^ Fintype.card G = 1)
    q ?_
  intro a
  rw [← map_pow, HerbrandH0.mk_eq_one_iff]
  refine ⟨(a : A), ?_⟩
  change (∏ g : G, g • (a : A)) =
    (a : A) ^ Fintype.card G
  calc
    (∏ g : G, g • (a : A)) =
        ∏ _g : G, (a : A) := by
      apply Finset.prod_congr rfl
      intro g _hg
      exact a.property g
    _ = (a : A) ^ Fintype.card G := by
      rw [Finset.prod_const, Finset.card_univ]

theorem ideleClassHerbrandH0_pow_finrank_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (q :
      letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    q ^ Module.finrank K L = 1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  rw [← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card]
  exact herbrandH0_pow_card_eq_one q

section NormQuotientCommutativity

local instance cyclicNormBase_isMulCommutative
    (A : Type) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

theorem ideleClassNormQuotient_pow_finrank_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (q : RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :
    q ^ Module.finrank K L = 1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    RelativeIdeleGroup.Cohomology.ideleClassHerbrandH0EquivNormQuotient K L
  have h :=
    ideleClassHerbrandH0_pow_finrank_eq_one K L (e.symm q)
  simpa only [map_pow, e.apply_symm_apply, map_one] using
    congrArg e h

theorem pow_injective_of_exponent_of_coprime
    {A : Type} [CommGroup A]
    (p d : ℕ)
    (hexponent : ∀ x : A, x ^ p = 1)
    (hcoprime : d.Coprime p) :
    Function.Injective (fun x : A => x ^ d) := by
  intro x y hxy
  change x ^ d = y ^ d at hxy
  have hdpow : (x * y⁻¹) ^ d = 1 := by
    calc
      (x * y⁻¹) ^ d = x ^ d * (y ^ d)⁻¹ := by
        rw [mul_pow, inv_pow]
      _ = 1 := by rw [hxy, mul_inv_cancel]
  have horder_d : orderOf (x * y⁻¹) ∣ d :=
    orderOf_dvd_of_pow_eq_one hdpow
  have horder_p : orderOf (x * y⁻¹) ∣ p :=
    orderOf_dvd_of_pow_eq_one (hexponent (x * y⁻¹))
  have horder_gcd :
      orderOf (x * y⁻¹) ∣ Nat.gcd d p :=
    Nat.dvd_gcd horder_d horder_p
  rw [hcoprime.gcd_eq_one] at horder_gcd
  have hxy_one : x * y⁻¹ = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder_gcd)
  exact mul_inv_eq_one.mp hxy_one

theorem ideleClassNormQuotient_pow_injective_of_coprime
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (d : ℕ)
    (hd : d.Coprime (Module.finrank K L)) :
    Function.Injective
      (fun q : RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L => q ^ d) := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    RelativeIdeleGroup.Cohomology.ideleClassHerbrandH0EquivNormQuotient K L
  have hpow :
      Function.Injective
        (fun x : HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup.ClassGroup K L) =>
          x ^ d) :=
    pow_injective_of_exponent_of_coprime
      (A := HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup.ClassGroup K L))
      (Module.finrank K L) d
      (ideleClassHerbrandH0_pow_finrank_eq_one K L) hd
  intro x y hxy
  apply e.symm.injective
  apply hpow
  exact
    ((map_pow e.symm x d).symm.trans (congrArg e.symm hxy)).trans
      (map_pow e.symm y d)

theorem pushoutNormQuotientMap_injective_of_coprime
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Function.Injective
      (pushoutNormQuotientMap K M L N) :=
  pushoutNormQuotientMap_injective_of_pow_injective
    K M L N
    (ideleClassNormQuotient_pow_injective_of_coprime
      K L (Module.finrank K M) hcoprime)

section IntermediateNormQuotientCommutativity

local instance cyclicNormRelative_isMulCommutative
    (A B : Type) [Field A] [NumberField A] [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable def actualPushoutNormQuotientMap
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K M] :
    RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L →
      RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N :=
  fun q =>
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M N (pushoutNormQuotientMap K M L N q)

@[simp]
theorem actualPushoutNormQuotientMap_mk
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K M]
    (c : IdeleClassGroup K) :
    actualPushoutNormQuotientMap K M L N
        (QuotientGroup.mk'
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (RelativeIdeleGroup.classInclusion K M c)) := by
  change
    intermediateClassNormQuotientBaseChangeMulEquiv
        K M N
        (pushoutNormQuotientMap K M L N
          (QuotientGroup.mk'
            (RelativeIdeleGroup.classNorm K L).range c)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm M N).range
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (RelativeIdeleGroup.classInclusion K M c))
  rw [pushoutNormQuotientMap_mk,
    intermediateClassNormQuotientBaseChangeMulEquiv_mk]

theorem actualPushoutNormQuotientMap_injective_of_coprime
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L] [IsGalois K M]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Function.Injective
      (actualPushoutNormQuotientMap K M L N) := by
  intro x y hxy
  apply
    pushoutNormQuotientMap_injective_of_coprime
      K M L N hcoprime
  apply
    (intermediateClassNormQuotientBaseChangeMulEquiv K M N).injective
  exact hxy

theorem ideleClassNormQuotient_card_le_actualPushout
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L] [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N)]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
  Nat.card_le_card_of_injective
    (actualPushoutNormQuotientMap K M L N)
    (actualPushoutNormQuotientMap_injective_of_coprime
      K M L N hcoprime)

theorem ideleClassNorm_index_le_prime_of_finrank_eq
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index ≤ p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let M := KummerTheory.PrimeCyclotomicBase K p
  let N := KummerTheory.PrimeCyclotomicPushout K L p
  let : Field N :=
    KummerTheory.primeCyclotomicPushoutField
      K L p hp hdegree
  let : Algebra L N :=
    Algebra.TensorProduct.rightAlgebra
  let : Algebra M N :=
    KummerTheory.primeCyclotomicPushoutAlgebra
      K L p hp hdegree
  let : FiniteDimensional M N :=
    Module.Finite.of_restrictScalars_finite K M N
  let : FiniteDimensional L N :=
    Module.Finite.of_restrictScalars_finite K L N
  let : NumberField N :=
    KummerTheory.primeCyclotomicPushout_numberField
      K L p hp hdegree
  let : IsGalois M N :=
    KummerTheory.primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hTargetIndex :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range.index = p := by
    calc
      (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range.index =
          Module.finrank M N := by
        simpa only [M, N, n] using
          (ideleClassNorm_index_eq_finrank_primePowerKummer
            (K := M) (E := N) n
            (KummerTheory.primeCyclotomicBase_primitiveRoots_nonempty
              (K := K) p hp)
            p 1 hp (by omega) (by simp [n])
            (KummerTheory.primeCyclotomicPushoutGalEquivPiZMod
              K L p hp hdegree))
      _ = p :=
        KummerTheory.primeCyclotomicPushout_finrank
          K L p hp hdegree
  have hTargetCard :
      Nat.card
          (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) =
        p := by
    rw [← Subgroup.index_eq_card]
    exact hTargetIndex
  let :
      Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
    Nat.finite_of_card_ne_zero (by
      rw [hTargetCard]
      exact hp.ne_zero)
  rw [Subgroup.index_eq_card]
  calc
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
        Nat.card
          (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
      ideleClassNormQuotient_card_le_actualPushout
        K M L N
        (KummerTheory.primeCyclotomicBase_finrank_coprime
          (K := K) (L := L) p hp hdegree)
    _ = p := hTargetCard

theorem ideleClassNormQuotient_card_le_actual_tower_mul
    (K M L : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)] :
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
        Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) := by
  let : Finite (RelativeIdeleGroup.ClassNormQuotient M L) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)
    infer_instance
  let : Finite (RelativeIdeleGroup.ClassNormQuotient K M) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)
    infer_instance
  change
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.ClassNormQuotient M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M)
  let e :=
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M L
  let :
      Finite
        (IntermediateClassNormQuotient K M L) :=
    Finite.of_injective e e.injective
  calc
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
        Nat.card
            (IntermediateClassNormQuotient K M L) *
          Nat.card
            (RelativeIdeleGroup.ClassNormQuotient K M) :=
      ideleClassNormQuotient_card_le_mul K M L
    _ =
        Nat.card (RelativeIdeleGroup.ClassNormQuotient M L) *
          Nat.card
            (RelativeIdeleGroup.ClassNormQuotient K M) := by
      rw [Nat.card_congr e.toEquiv]

end IntermediateNormQuotientCommutativity

theorem relativeIdeleClassNorm_index_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index =
      Module.finrank K L := by
  classical
  induction hfinrank : Module.finrank K L using
      Nat.strong_induction_on generalizing K L with
  | ind degree ih =>
    by_cases hdegreeOne : Module.finrank K L = 1
    · have hsurjective :
          Function.Surjective
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K L) := by
        intro c
        refine
          ⟨RelativeIdeleGroup.classInclusion K L c, ?_⟩
        calc
          RelativeIdeleGroup.Cohomology.ideleClassNorm K L
                (RelativeIdeleGroup.classInclusion K L c) =
              c ^ Module.finrank K L :=
            ideleClassNorm_classInclusion K L c
          _ = c := by rw [hdegreeOne, pow_one]
      have hRange :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range = ⊤ :=
        MonoidHom.range_eq_top.mpr hsurjective
      rw [hRange, Subgroup.index_top, ← hfinrank, hdegreeOne]
    · have hdegreeLarge :
          1 < Module.finrank K L := by
        have hpositive : 0 < Module.finrank K L :=
          Module.finrank_pos
        omega
      let p :=
        cyclicDegreePrime
          (K := K) (L := L) hdegreeLarge
      let M :=
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegreeLarge
      let : IsGalois K M :=
        cyclicPrimeDegreeIntermediate_isGalois
          (K := K) (L := L) hdegreeLarge
      let : IsGalois M L :=
        cyclicPrimeDegreeIntermediate_top_isGalois
          (K := K) (L := L) hdegreeLarge
      let : IsCyclic (M ≃ₐ[K] M) :=
        cyclicPrimeDegreeIntermediate_base_isCyclic
          (K := K) (L := L) hdegreeLarge
      let : IsCyclic (L ≃ₐ[M] L) :=
        cyclicPrimeDegreeIntermediate_top_isCyclic
          (K := K) (L := L) hdegreeLarge
      let : NumberField M :=
        NumberField.of_module_finite K M
      have hp : p.Prime := by
        simpa only [p] using
          cyclicDegreePrime_prime
            (K := K) (L := L) hdegreeLarge
      have hBaseDegree :
          Module.finrank K M = p := by
        simpa only [M, p] using
          cyclicPrimeDegreeIntermediate_finrank
            (K := K) (L := L) hdegreeLarge
      have hTopDegree :
          Module.finrank M L =
            Module.finrank K L / p := by
        simpa only [M, p] using
          cyclicPrimeDegreeIntermediate_top_finrank
            (K := K) (L := L) hdegreeLarge
      have hTopLt :
          Module.finrank M L <
            Module.finrank K L := by
        rw [hTopDegree]
        exact
          Nat.div_lt_self Module.finrank_pos hp.one_lt
      have hTopLtDegree :
          Module.finrank M L < degree := by
        exact hTopLt.trans_eq hfinrank
      have hTopIndex :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm M L).range.index =
            Module.finrank M L :=
        ih (Module.finrank M L) hTopLtDegree M L rfl
      have hBaseUpper :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index ≤
            Module.finrank K M := by
        rw [hBaseDegree]
        exact
          ideleClassNorm_index_le_prime_of_finrank_eq
            K M p hp hBaseDegree
      obtain ⟨sigmaM, hsigmaM⟩ :=
        IsCyclic.exists_generator (α := M ≃ₐ[K] M)
      have hBaseLower :
          Module.finrank K M ≤
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
        GlobalClassFieldTheory.Cohomology.finrank_le_ideleClassNorm_index
          (K := K) (L := M) sigmaM hsigmaM
      have hBaseIndex :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index =
            Module.finrank K M :=
        le_antisymm hBaseUpper hBaseLower
      have hTopCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) =
            Module.finrank M L := by
        rw [← Subgroup.index_eq_card]
        exact hTopIndex
      have hBaseCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) =
            Module.finrank K M := by
        rw [← Subgroup.index_eq_card]
        exact hBaseIndex
      let :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hTopCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      let :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
        Nat.finite_of_card_ne_zero (by
          rw [hBaseCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      have hUpperCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
            Module.finrank K L := by
        calc
          Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
              Nat.card
                  (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
                Nat.card
                  (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
            ideleClassNormQuotient_card_le_actual_tower_mul
              K M L
          _ =
              Module.finrank M L *
                Module.finrank K M := by
            rw [hTopCard, hBaseCard]
          _ = Module.finrank K L := by
            rw [Nat.mul_comm,
              Module.finrank_mul_finrank K M L]
      have hUpper :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index ≤
            Module.finrank K L := by
        rw [Subgroup.index_eq_card]
        exact hUpperCard
      obtain ⟨sigma, hsigma⟩ :=
        IsCyclic.exists_generator (α := L ≃ₐ[K] L)
      have hLower :
          Module.finrank K L ≤
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index :=
        GlobalClassFieldTheory.Cohomology.finrank_le_ideleClassNorm_index
          (K := K) (L := L) sigma hsigma
      exact (le_antisymm hUpper hLower).trans hfinrank

theorem ideleClassNorm_index_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    (OrdinaryIdeleClass.normToBase K L).range.index =
      Module.finrank K L := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    relativeIdeleClassNorm_index_eq_finrank_cyclic K L

theorem relativeIdeleClassNormQuotient_finite_of_actual_tower
    (K M L : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)] :
    Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) := by
  let : IsMulCommutative (RelativeIdeleGroup.ClassGroup K M) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  let : Finite (RelativeIdeleGroup.ClassNormQuotient M L) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)
    infer_instance
  let : Finite (RelativeIdeleGroup.ClassNormQuotient K M) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)
    infer_instance
  change Finite (RelativeIdeleGroup.ClassNormQuotient K L)
  let e :=
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M L
  let :
      Finite
        (IntermediateClassNormQuotient K M L) :=
    Finite.of_injective e e.injective
  let f :=
    intermediateToCompositeNormQuotient K M L
  let g :=
    compositeToBaseNormQuotient K M L
  let :
      Fintype
        (IntermediateClassNormQuotient K M L) :=
    Fintype.ofFinite _
  let :
      Fintype (RelativeIdeleGroup.ClassNormQuotient K M) :=
    Fintype.ofFinite _
  let :
      Fintype
        (TowerCompositeClassNormQuotient K M L) :=
    Group.fintypeOfKerEqRange f g
      (intermediateToCompositeNormQuotient_range_eq_ker
        K M L).symm
  exact
    Finite.of_equiv
      (TowerCompositeClassNormQuotient K M L)
      (towerCompositeClassNormQuotientEquiv
        K M L).toEquiv

theorem
    relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ∧
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
        Module.finrank K L := by
  classical
  induction hfinrank : Module.finrank K L using
      Nat.strong_induction_on generalizing K L with
  | ind degree ih =>
    by_cases hdegreeOne : Module.finrank K L = 1
    · have hAutCard :
          Nat.card (L ≃ₐ[K] L) = 1 := by
        rw [IsGalois.card_aut_eq_finrank K L, hdegreeOne]
      let : Subsingleton (L ≃ₐ[K] L) :=
        (Nat.card_eq_one_iff_unique.mp hAutCard).1
      let : IsCyclic (L ≃ₐ[K] L) := inferInstance
      have hCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) =
            1 := by
        rw [← Subgroup.index_eq_card,
          relativeIdeleClassNorm_index_eq_finrank_cyclic K L,
          hdegreeOne]
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hCard]
          exact one_ne_zero)
      exact
        ⟨inferInstance, by
          rw [hCard, ← hfinrank, hdegreeOne]⟩
    · have hdegreeLarge :
          1 < Module.finrank K L := by
        have hpositive : 0 < Module.finrank K L :=
          Module.finrank_pos
        omega
      let M :=
        primeOrderFixedField
          (K := K) (L := L) hdegreeLarge
      let : NumberField M :=
        NumberField.of_module_finite K M
      let : IsAbelianGalois K M := inferInstance
      let : IsAbelianGalois M L := inferInstance
      let : IsCyclic (L ≃ₐ[M] L) :=
        primeOrderFixedField_isCyclic
          (K := K) (L := L) hdegreeLarge
      have hp :
          (fixedFieldPrime
            (K := K) (L := L) hdegreeLarge).Prime :=
        fixedFieldPrime_prime
          (K := K) (L := L) hdegreeLarge
      have hTopDegree :
          Module.finrank M L =
            fixedFieldPrime
              (K := K) (L := L) hdegreeLarge := by
        simpa only [M] using
          (primeOrderFixedField_finrank
            (K := K) (L := L) hdegreeLarge)
      have hTopLarge :
          1 < Module.finrank M L := by
        rw [hTopDegree]
        exact hp.one_lt
      have hBaseLt :
          Module.finrank K M < Module.finrank K L := by
        calc
          Module.finrank K M <
              Module.finrank K M * Module.finrank M L :=
            (Nat.lt_mul_iff_one_lt_right
              Module.finrank_pos).2 hTopLarge
          _ = Module.finrank K L :=
            Module.finrank_mul_finrank K M L
      have hBaseLtDegree :
          Module.finrank K M < degree :=
        hBaseLt.trans_eq hfinrank
      have hBaseData :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) ∧
            Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) ≤
              Module.finrank K M :=
        ih (Module.finrank K M) hBaseLtDegree K M rfl
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
        hBaseData.1
      have hTopCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) =
            Module.finrank M L := by
        rw [← Subgroup.index_eq_card]
        exact relativeIdeleClassNorm_index_eq_finrank_cyclic M L
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hTopCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :=
        relativeIdeleClassNormQuotient_finite_of_actual_tower
          K M L
      refine ⟨inferInstance, ?_⟩
      calc
        Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
            Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
              Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
          ideleClassNormQuotient_card_le_actual_tower_mul
            K M L
        _ =
            Module.finrank M L *
              Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) := by
          rw [hTopCard]
        _ ≤ Module.finrank M L * Module.finrank K M :=
          Nat.mul_le_mul_left _ hBaseData.2
        _ = Module.finrank K L := by
          rw [Nat.mul_comm,
            Module.finrank_mul_finrank K M L]
        _ = degree := hfinrank

theorem ideleClassNormQuotient_finite_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    (relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
      K L).1

theorem ideleClassNormQuotient_card_le_finrank_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Nat.card
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≤
      Module.finrank K L := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    (relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
      K L).2

theorem ideleClass_lowDegree_card_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Nat.card
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) =
        Module.finrank K L ∧
      Nat.card
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L) sigma) =
        1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let : IsCyclic (L ≃ₐ[K] L) :=
    ⟨⟨sigma, hsigma⟩⟩
  obtain ⟨hC, hCvalue⟩ :=
    GlobalClassFieldTheory.Cohomology.ideleClass_herbrandQuotient_eq_card_of_supported_local_calculation
      (K := K) (L := L)
      (ideleClassHerbrandSupport
        (K := K) (L := L))
      sigma hsigma
      (relativeSupportedAboveHerbrandSupport_sup_principal_eq_top
        (K := K) (L := L))
      (GlobalClassFieldTheory.Cohomology.chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
        (K := K) (L := L))
  let :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :=
    hC.1
  let :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    hC.2
  have hQuotient :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.ClassGroup K L)
          sigma =
        (Module.finrank K L : ℚ) := by
    simpa only [Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank K L] using
      hCvalue
  have hH0 :
      Nat.card
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) =
        Module.finrank K L := by
    calc
      Nat.card
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index :=
        (RelativeIdeleGroup.Cohomology.ideleClassNorm_index_eq_herbrandH0_card
          K L).symm
      _ = Module.finrank K L :=
        relativeIdeleClassNorm_index_eq_finrank_cyclic K L
  exact
    CyclicCohomology.lowDegree_card_eq_of_herbrandQuotient_eq_nat_of_le
      sigma (Module.finrank K L) Module.finrank_pos
      hQuotient hH0.le

theorem ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) 0) ∧
      Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1)) ∧
      Nat.card
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) 0) =
        Module.finrank K L ∧
      Nat.card
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1)) =
        1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  have hHerbrand :=
    ideleClass_lowDegree_card_eq_finrank_cyclic
      K L sigma hsigma
  let :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hHerbrand.1]
      exact Nat.ne_of_gt Module.finrank_pos)
  let :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    Nat.finite_of_card_ne_zero (by
      rw [hHerbrand.2]
      exact one_ne_zero)
  let e0 :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) 0 ≃
        Additive
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)).toLinearEquiv.toEquiv
  let em :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1) ≃
        Additive
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    (tateHMinusOneIsoHerbrandHMinusOne
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      sigma hsigma).toLinearEquiv.toEquiv
  let :
      Finite
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) 0) :=
    Finite.of_injective e0 e0.injective
  let :
      Finite
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) :=
    Finite.of_injective em em.injective
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · calc
      Nat.card
            (tateCohomology
              (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) 0) =
          Nat.card
            (Additive
              (HerbrandH0 (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L))) :=
        Nat.card_congr e0
      _ = Module.finrank K L := by
        change
          Nat.card
              (HerbrandH0 (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) =
            Module.finrank K L
        exact hHerbrand.1
  · calc
      Nat.card
            (tateCohomology
              (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) (-1)) =
          Nat.card
            (Additive
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L) sigma)) :=
        Nat.card_congr em
      _ = 1 := by
        change
          Nat.card
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L) sigma) =
            1
        exact hHerbrand.2

theorem ideleClass_tateHMinusOne_subsingleton_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Subsingleton
      (Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1))) := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  have h :=
    ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
      K L sigma hsigma
  change
    Subsingleton
      (tateCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) (-1))
  exact (Nat.card_eq_one_iff_unique.mp h.2.2.2).1

theorem fieldUnitsHerbrandHMinusOne_subsingleton
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    Subsingleton (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let e :=
    LocalClassFieldTheory.herbrandHminusOneEquivUnitsTateHminusOne
      K L σ hσ
  constructor
  intro x y
  apply e.injective
  have hTateSubsingleton :
      Subsingleton
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) (-1)) :=
    (Nat.card_eq_one_iff_unique.mp
      (LocalClassFieldTheory.unitsTateHminusOne_card_eq_one
        K L σ hσ)).1
  exact hTateSubsingleton.elim (e x) (e y)

theorem fieldUnitsHerbrandHMinusOne_card_eq_one
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    Nat.card (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) :=
    fieldUnitsHerbrandHMinusOne_subsingleton K L σ hσ
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, ⟨1⟩⟩

theorem principalIdelesHerbrandHMinusOne_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    Subsingleton
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let e :=
    fieldUnitsHerbrandHMinusOneEquivPrincipalIdeles
      K L σ
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) :=
    fieldUnitsHerbrandHMinusOne_subsingleton K L σ hσ
  constructor
  intro x y
  apply e.symm.injective
  exact Subsingleton.elim (e.symm x) (e.symm y)

theorem principalIdelesHerbrandHMinusOne_card_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    Nat.card
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.principalSubgroup K L) σ) :=
    principalIdelesHerbrandHMinusOne_subsingleton K L σ hσ
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, ⟨1⟩⟩

end NormQuotientCommutativity

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassFormation
section
namespace GlobalClassFieldTheory

open scoped NumberField TensorProduct
open NumberField
open CyclicCohomology ClassFormation
open LocalClassFieldTheory

noncomputable section

open CategoryTheory

namespace Reciprocity

theorem rationalIdeleClassRepresentation_satisfiesClassFieldAxiom :
    SatisfiesClassFieldAxiom rationalIdeleClassRepresentation := by
  rintro ⟨K, hKfinite⟩
  rintro ⟨L, hLK, hnormal, hfinite, g, hg⟩
  let := hKfinite
  let := hnormal
  let := hfinite
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let : Fintype Q := Fintype.ofFinite Q
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let eQ : Q ≃* Gal(E / F) :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let g' : Gal(E / F) := eQ g
  have hg' : ∀ σ : Gal(E / F),
      σ ∈ Subgroup.zpowers g' :=
    map_cyclicGenerator eQ g hg
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  have hIdeleClassTateCard :=
    ClassFieldAxiom.ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
      F E g' hg'
  let : IsCyclic Q :=
    CyclicCohomology.isCyclic_of_generator g hg
  let : CommGroup Q := IsCyclic.commGroup
  let : IsCyclic (Gal(E / F)) :=
    CyclicCohomology.isCyclic_of_generator g' hg'
  let : CommGroup (Gal(E / F)) := IsCyclic.commGroup
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let U :=
    Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E)
  let eM : M ≅ Rep.res eQ.toMonoidHom U := by
    let e :=
      rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
    refine Rep.mkIso (Representation.Equiv.mk e.toIntLinearEquiv ?_)
    intro q
    apply LinearMap.ext
    intro x
    exact
      rationalAbstractExtensionIdeleClassEquiv_action
        K L hLK hnormal q x
  let eH0 :
      (Rep.FiniteCyclicGroup.normHomCompSub M g).homology ≅
        (Rep.FiniteCyclicGroup.normHomCompSub U g').homology :=
    (normHomCompSubHomologyIsoOfRepIso eM g) ≪≫
      normHomCompSubHomologyResEquivIso eQ U g
  let eHm1 :
      (Rep.FiniteCyclicGroup.subCompNormHom M g).homology ≅
        (Rep.FiniteCyclicGroup.subCompNormHom U g').homology :=
    (subCompNormHomHomologyIsoOfRepIso eM g) ≪≫
      subCompNormHomHomologyResEquivIso eQ U g
  let eTateH0 :
      tateCohomology M 0 ≅ tateCohomology U 0 :=
    TateCohomology.isoFiniteCyclicZero M g hg ≪≫ eH0 ≪≫
      (TateCohomology.isoFiniteCyclicZero U g' hg').symm
  let eTateHm1 :
      tateCohomology M (-1) ≅ tateCohomology U (-1) :=
    TateCohomology.isoFiniteCyclicNegOne M g hg ≪≫ eHm1 ≪≫
      (TateCohomology.isoFiniteCyclicNegOne U g' hg').symm
  let : Finite (tateCohomology U 0) := hIdeleClassTateCard.1
  let : Finite (tateCohomology U (-1)) := hIdeleClassTateCard.2.1
  let : Finite (tateCohomology M 0) :=
    Finite.of_equiv
      (tateCohomology U 0) eTateH0.symm.toLinearEquiv.toEquiv
  let : Finite (tateCohomology M (-1)) :=
    Finite.of_equiv
      (tateCohomology U (-1)) eTateHm1.symm.toLinearEquiv.toEquiv
  refine
    { finiteTateHZero := by
        change Finite (tateCohomology M 0)
        infer_instance
      finiteTateHMinusOne := by
        change Finite (tateCohomology M (-1))
        infer_instance
      tateHZero_card := ?_
      tateHMinusOne_card := ?_ }
  · change Nat.card (tateCohomology M 0) =
      ((DegreeData.FiniteAbstractExtension.ofInclusion
        L K hLK).degree : ℕ)
    calc
      Nat.card (tateCohomology M 0) =
          Nat.card (tateCohomology U 0) :=
        Nat.card_congr eTateH0.toLinearEquiv.toEquiv
      _ = Module.finrank F E := hIdeleClassTateCard.2.2.1
      _ =
          ((DegreeData.FiniteAbstractExtension.ofInclusion
            L K hLK).degree : ℕ) :=
        (finiteAbstractExtension_degree_eq_finrank
          ℚ (SeparableClosure ℚ) K L hLK hnormal
            hKfinite hfinite).symm
  · change Nat.card (tateCohomology M (-1)) = 1
    calc
      Nat.card (tateCohomology M (-1)) =
          Nat.card (tateCohomology U (-1)) :=
        Nat.card_congr eTateHm1.toLinearEquiv.toEquiv
      _ = 1 := hIdeleClassTateCard.2.2.2

end Reciprocity

end
end GlobalClassFieldTheory
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SUnitKummerNormCore
section
open scoped NumberField Classical BigOperators

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom
open KummerTheory

variable {K : Type} [Field K] [NumberField K]

theorem even_or_no_realInfinitePlace_of_primitiveRoots
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hn : 1 < (n : ℕ)) :
    Even (n : ℕ) ∨
      ∀ w : InfinitePlace K, ¬ w.IsReal := by
  by_cases hnEven : Even (n : ℕ)
  · exact Or.inl hnEven
  · refine Or.inr ?_
    have hnNeTwo : (n : ℕ) ≠ 2 := by
      intro hnTwo
      apply hnEven
      rw [hnTwo]
      exact ⟨1, by omega⟩
    have hnLarge : 2 < (n : ℕ) := by
      omega
    obtain ⟨zeta, hzeta⟩ := hmu
    have hzetaPrimitive :
        IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).mp hzeta
    have hRealZero :
        InfinitePlace.nrRealPlaces K = 0 :=
      InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        hnLarge hzetaPrimitive
    intro w hwReal
    have hRealPos :
        0 < InfinitePlace.nrRealPlaces K :=
      Fintype.card_pos_iff.mpr ⟨⟨w, hwReal⟩⟩
    omega

noncomputable def sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ := Units.mk0 ((n : ℕ) : K) hnK
  (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
    chosenUnitFiniteSupport (K := K) nUnit

theorem subset_sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    S ⊆ sUnitKummerNormSupport (K := K) n S := by
  intro v hv
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ hv)

theorem valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ sUnitKummerNormSupport (K := K) n S) :
    w.valuation K ((n : ℕ) : K) = 1 := by
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ := Units.mk0 ((n : ℕ) : K) hnK
  have hwSupport :
      w ∉ chosenUnitFiniteSupport (K := K) nUnit := by
    intro hwSupport
    apply hw
    exact Finset.mem_union_right _ hwSupport
  have hnUnitVal :
      w.valuation K (nUnit : K) = 1 :=
    (mem_SUnitGroup_iff
      (K := K)
      (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
        (mem_sUnitGroup_chosenUnitFiniteSupport
          (K := K) nUnit)
        w hwSupport
  change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
  exact hnUnitVal

theorem mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w.asIdeal ∣ Ideal.span {((n : ℕ) : 𝓞 K)}) :
    w ∈ sUnitKummerNormSupport (K := K) n S := by
  by_contra hwSupport
  have hnValLt :
      w.valuation K ((n : ℕ) : K) < 1 := by
    simpa using
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd
        (K := K) w ((n : ℕ) : 𝓞 K)).2 hw
  exact
    (ne_of_lt hnValLt)
      (valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
        (K := K) n S hwSupport)

theorem supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K)
          (sUnitKummerNormSupport (K := K) n S : Set _) ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  apply top_unique
  rw [
    ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
      (K := K)]
  apply sup_le_sup
  · apply IdeleGroup.supportedAt_mono
    intro v hv
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ hv)
  · exact le_rfl

theorem
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    principalIdelePowerLocalUnitSubgroup (K := K) n S' ∅ =
      sUnitNthPowersInField (K := K) n S' := by
  classical
  dsimp only
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let S' := sUnitKummerNormSupport (K := K) n S
  change
    principalIdelePowerLocalUnitSubgroup (K := K) n S' ∅ =
      sUnitNthPowersInField (K := K) n S'
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top
        (K := K) n S
  apply le_antisymm
  · intro b hb
    have hbData :=
      (mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S' ∅
        (IdeleGroup.principalIdele K b)).mp hb
    have hbSUnit :
        b ∈ SUnitGroup (K := K) S' := by
      simpa only [Finset.union_empty] using
        (principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
          (K := K) n S' ∅ hb)
    let M := KummerTheory.chosenSimpleKummerExtension K n hnK b
    let : FiniteDimensional K M :=
      KummerTheory.chosenSimpleKummerExtension_finiteDimensional
        K n hnK b
    let : IsAbelianGalois K M :=
      KummerTheory.chosenSimpleKummerExtension_isAbelianGalois
        K n hnK hmu b
    let : NumberField M :=
      NumberField.of_module_finite K M
    let : (RelativeIdeleGroup.principalSubgroup K M).Normal :=
      ⟨fun x hx g => by
        have hconj : g * x * g⁻¹ = x := by
          rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]
        rwa [hconj]⟩
    have hSplitS :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∈ S' →
          FinitePlaceSplitsCompletely
            (K := K) (L := M) w := by
      intro w hw
      have hbLocal := hbData.2.1 w hw
      have hprincipal :
          IdeleGroup.finiteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K (w.adicCompletion K)).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hInfiniteTop :
        ∀ w : InfinitePlace K,
          infiniteTensorNormSubgroup
            (K := K) (L := M) w = ⊤ := by
      intro w
      have hbLocal := hbData.1 w
      have hprincipal :
          IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K w.Completion).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hAway :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S' →
          ChosenFinitePlaceIsUnramified
            (K := K) (L := M) w := by
      intro w hw
      have hbVal :
          w.valuation K (b : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K) S' b).mp hbSUnit w hw
      have hnVal :
          w.valuation K ((n : ℕ) : K) = 1 := by
        exact
          valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
            (K := K) n S hw
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
          (K := K) n hnK hmu b w hbVal hnVal
    have hNormTop :
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range =
          ⊤ := by
      apply top_unique
      intro c _
      obtain ⟨a, rfl⟩ :=
        QuotientGroup.mk'_surjective
          (IdeleGroup.principalSubgroup K) c
      have ha :
          a ∈
            IdeleGroup.supportedAt
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
              IdeleGroup.principalSubgroup K := by
        rw [hLarge]
        exact Subgroup.mem_top a
      rcases Subgroup.mem_sup.mp ha with
        ⟨u, hu, q, hq, huq⟩
      have hInfinite :
          ∀ w : InfinitePlace K,
            IdeleGroup.infiniteComponent w u ∈
              infiniteTensorNormSubgroup
                (K := K) (L := M) w := by
        intro w
        rw [hInfiniteTop w]
        exact Subgroup.mem_top _
      have hFinite :
          ∀ w : HeightOneSpectrum (𝓞 K),
            IdeleGroup.finiteComponent w u ∈
              (localTensorNorm
                (K := K) (L := M) w).range := by
        intro w
        rw [
          finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
            (K := K) (L := M) w]
        by_cases hwS : w ∈ S'
        · rw [
            chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
              (K := K) (L := M) w (hSplitS w hwS)]
          exact Subgroup.mem_top _
        · apply
            adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := M) w (hAway w hwS)
          exact
            (IdeleGroup.mem_supportedAt_iff
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) u).mp
                hu w (by simpa using hwS)
      have huNorm :
          u ∈ (RelativeIdeleGroup.norm K M).range :=
        (mem_relativeIdeleNorm_range_iff_localTensorNorms
          (K := K) (L := M) u).2
            ⟨hInfinite, hFinite⟩
      obtain ⟨z, hz⟩ := huNorm
      refine
        ⟨QuotientGroup.mk'
            (RelativeIdeleGroup.principalSubgroup K M) z, ?_⟩
      rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
      change
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) u =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a
      have hqOne :
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) q = 1 :=
        (QuotientGroup.eq_one_iff q).mpr hq
      rw [← huq, map_mul, hqOne]
      exact
        (mul_one
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) u :
            IdeleClassGroup K)).symm
    let : IsCyclic (M ≃ₐ[K] M) := by
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_isCyclic
          K n hnK hmu b
    obtain ⟨sigma, hsigma⟩ :=
      IsCyclic.exists_generator (α := M ≃ₐ[K] M)
    have hLower :
        Module.finrank K M ≤
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
      Cohomology.finrank_le_ideleClassNorm_index
        (K := K) (L := M) sigma hsigma
    have hDegreeLe :
        Module.finrank K M ≤ 1 := by
      simpa only [hNormTop, Subgroup.index_top] using hLower
    have hDegree :
        Module.finrank K M = 1 :=
      le_antisymm hDegreeLe Module.finrank_pos
    have hAlgMap :
        Function.Bijective (algebraMap K M) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp
        hDegree
    let beta : Mˣ :=
      KummerTheory.chosenSimpleKummerRootUnit K n hnK b
    have hbeta :
        beta ^ (n : ℕ) =
          Units.map (algebraMap K M).toMonoidHom b := by
      simpa only [M, beta] using
        KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b
    obtain ⟨x, hx⟩ := hAlgMap.2 (beta : M)
    have hx_ne : x ≠ 0 := by
      intro hx_zero
      apply beta.ne_zero
      calc
        (beta : M) = algebraMap K M x := hx.symm
        _ = 0 := by rw [hx_zero, map_zero]
    let xUnit : Kˣ := Units.mk0 x hx_ne
    have hbPower :
        b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
      apply (MonoidHom.mem_range (G := Kˣ)).mpr
      refine ⟨xUnit, ?_⟩
      rw [powMonoidHom_apply]
      apply Units.ext
      apply (algebraMap K M).injective
      change
        algebraMap K M (x ^ (n : ℕ)) =
          algebraMap K M (b : K)
      calc
        algebraMap K M (x ^ (n : ℕ)) =
            (beta : M) ^ (n : ℕ) := by
          rw [map_pow, hx]
        _ = algebraMap K M (b : K) := by
          simpa using congrArg Units.val hbeta
    exact
      (mem_sUnitNthPowersInField_iff
        (K := K) n S' b).2
          ⟨hbSUnit, hbPower⟩
  · simpa only [Finset.union_empty] using
      sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
        (K := K) n S' ∅

theorem card_ideleClassPowerLocalUnitQuotient_on_kummerNormSupport
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' ∅) =
      (n : ℕ) ^ totalPlaceCard (K := K) S' := by
  classical
  dsimp only
  let S' := sUnitKummerNormSupport (K := K) n S
  change
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' ∅) =
      (n : ℕ) ^ totalPlaceCard (K := K) S'
  have hPrincipal :
      principalIdelePowerLocalUnitSubgroup
          (K := K) n S' ∅ =
        sUnitNthPowersInField (K := K) n S' := by
    simpa only [S'] using
      principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport
        (K := K) n hmu S
  have hDen :
      sUnitPrincipalIdelePowerSubgroup
          (K := K) n S' ∅ =
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) (S' ∪ ∅) →*
            SUnitGroup (K := K) (S' ∪ ∅)).range := by
    unfold sUnitPrincipalIdelePowerSubgroup
    rw [Finset.union_empty]
    rw [hPrincipal, sUnitNthPowersInField]
    exact
      Subgroup.comap_map_eq_self_of_injective
        (SUnitGroup (K := K) S').subtype_injective _
  have hDiv :
      ∀ w : HeightOneSpectrum (𝓞 K),
        w.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          w ∈ S' := by
    intro w hwDvd
    exact
      mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast
        (K := K) n S hwDvd
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top
        (K := K) n S
  have hProduct :=
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S' ∅ hDiv
      (by
        simpa only [Finset.coe_empty, Set.union_empty] using hLarge)
  rw [hDen,
    card_sUnit_nthPowerQuotient
      (K := K) (S' ∪ ∅) n hmu] at hProduct
  simp only [Finset.union_empty] at hProduct
  have hPower :
      (n : ℕ) ^ (2 * totalPlaceCard (K := K) S') =
        (n : ℕ) ^ totalPlaceCard (K := K) S' *
          (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    rw [two_mul, pow_add]
  exact
    Nat.eq_of_mul_eq_mul_left
      (pow_pos n.pos (totalPlaceCard (K := K) S'))
      (hProduct.trans hPower)

theorem
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_fullSUnitKummerExtension
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    letI : FiniteDimensional K E :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n
        (by exact_mod_cast n.ne_zero) hmu S'
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' ∅) =
      Module.finrank K E := by
  classical
  dsimp only
  let S' := sUnitKummerNormSupport (K := K) n S
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  calc
    Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' ∅) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
      simpa only [S'] using
        card_ideleClassPowerLocalUnitQuotient_on_kummerNormSupport
          (K := K) n hmu S
    _ = Nat.card Gal(E/K) := by
      symm
      simpa only [E] using
        card_fullSUnitKummerExtension_galois
          (K := K) (Omega := Omega) n hnK hmu S'
    _ = Module.finrank K E :=
      IsGalois.card_aut_eq_finrank K E

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.KummerNormDescent
section
open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open AlgebraicNumberTheory.Valuations
open GlobalClassFieldTheory.ClassFieldAxiom

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

theorem ideleNorm_mem_powerLocalUnitSubgroup_of_supports_above
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (S' : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ W : HeightOneSpectrum (𝓞 L),
      W ∈ S' ↔ finitePlaceBelow (K := K) W ∈ S)
    {a : IdeleGroup L}
    (ha :
      a ∈ idelePowerLocalUnitSubgroup (K := L) n S' ∅) :
    IdeleGroup.norm K L a ∈
      idelePowerLocalUnitSubgroup (K := K) n S ∅ := by
  classical
  rw [mem_idelePowerLocalUnitSubgroup_iff] at ha ⊢
  obtain ⟨haInfinite, haSupported, haAway⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro w
    let : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = w},
        W.1.1.LiesOver w.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    rw [IdeleGroup.infiniteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    obtain ⟨x, hx⟩ :=
      (MonoidHom.mem_range
        (G := W.1.Completionˣ)).mp
        (haInfinite W.1)
    apply
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr
    refine
      ⟨LocalFieldTheory.normUnits
          w.Completion W.1.Completion x, ?_⟩
    rw [powMonoidHom_apply] at hx ⊢
    rw [← hx, map_pow]
  · intro v₀ hv₀
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    let :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let : Fintype {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    rw [IdeleGroup.finiteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    have hWS : W.1 ∈ S' :=
      (hS W.1).2 (by simpa only [W.2] using hv₀)
    obtain ⟨x, hx⟩ :=
      (MonoidHom.mem_range
        (G := (W.1.adicCompletion L)ˣ)).mp
        (haSupported W.1 hWS)
    apply
      (MonoidHom.mem_range
        (G := (v₀.adicCompletion K)ˣ)).mpr
    refine
      ⟨LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L) x, ?_⟩
    rw [powMonoidHom_apply] at hx ⊢
    rw [← hx, map_pow]
  · intro v₀ hv₀
    simp only [Finset.union_empty] at hv₀
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    let :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let : Fintype {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    rw [IdeleGroup.finiteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    have hWaway : W.1 ∉ S' := by
      intro hWS
      have hbelow := (hS W.1).1 hWS
      exact hv₀ (by simpa only [W.2] using hbelow)
    have hWunit :
        IdeleGroup.finiteComponent W.1 a ∈
          (W.1.adicCompletionIntegers L).units :=
      haAway W.1 (by
        simpa only [Finset.union_empty] using hWaway)
    let z : (W.1.adicCompletionIntegers L).units :=
      ⟨IdeleGroup.finiteComponent W.1 a, hWunit⟩
    simpa only [z, Subgroup.coe_subtype] using
      IdeleGroup.finitePlace_normUnits_mem_integerUnits
        (K := K) (L := L) v₀ W z

theorem ideleClassNorm_map_powerLocalUnitSubgroup_le_of_supports_above
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (S' : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ W : HeightOneSpectrum (𝓞 L),
      W ∈ S' ↔ finitePlaceBelow (K := K) W ∈ S) :
    (ideleClassPowerLocalUnitSubgroup (K := L) n S' ∅).map
        (OrdinaryIdeleClass.normToBase K L) ≤
      ideleClassPowerLocalUnitSubgroup (K := K) n S ∅ := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨a, ha, rfl⟩ :=
    (mem_ideleClassPowerLocalUnitSubgroup_iff
      (K := L) n S' ∅ c).mp hc
  rw [ideleClassNorm_mk]
  exact
    (mem_ideleClassPowerLocalUnitSubgroup_iff
      (K := K) n S ∅ _).2
      ⟨IdeleGroup.norm K L a,
        ideleNorm_mem_powerLocalUnitSubgroup_of_supports_above
          (K := K) (L := L) n S S' hS ha,
        rfl⟩

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PowerCongruenceCore
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

theorem ideleClassPowerLocalUnitSubgroup_le_closedFiniteIndexSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support ⊆ S) :
    ideleClassPowerLocalUnitSubgroup
        (K := K)
        ⟨H.index,
          Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
        S ∅ ≤
      H := by
  let n : ℕ+ :=
    ⟨H.index,
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  let m : RayClass.Modulus K :=
    RayClass.modulusInsideClosedFiniteIndex H hclosed
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  rintro _ ⟨a, ha, rfl⟩
  have ha' :=
    (mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S ∅ a).1 ha
  choose bInf hbInf using ha'.1
  choose bS hbS using
    fun v : ↥S => ha'.2.1 v.1 v.2
  let b : IdeleGroup K :=
    (ContinuousMulEquiv.piUnits.symm bInf,
      IdeleGroup.finiteIdeleOfFinset S bS)
  let u : IdeleGroup K :=
    a * (b ^ (n : ℕ))⁻¹
  have hbInfComponent (w : InfinitePlace K) :
      IdeleGroup.infiniteComponent w b = bInf w := by
    change
      ContinuousMulEquiv.piUnits
          (ContinuousMulEquiv.piUnits.symm bInf) w =
        bInf w
    exact congrFun
      (ContinuousMulEquiv.piUnits.apply_symm_apply bInf) w
  have hbInfPow (w : InfinitePlace K) :
      (bInf w) ^ (n : ℕ) =
        IdeleGroup.infiniteComponent w a := by
    exact hbInf w
  have hbFiniteComponent
      (v : ↥S) :
      IdeleGroup.finiteComponent v.1 b = bS v := by
    exact IdeleGroup.finiteIdeleOfFinset_apply_mem S bS v
  have hbFinitePow
      (v : ↥S) :
      (bS v) ^ (n : ℕ) =
        IdeleGroup.finiteComponent v.1 a := by
    exact hbS v
  have huInfinite :
      u.1 ∈ m.infiniteCongruenceSubgroup := by
    rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local]
    intro w
    have huComponent :
        IdeleGroup.infiniteComponent w u = 1 := by
      calc
        IdeleGroup.infiniteComponent w u =
            IdeleGroup.infiniteComponent w a *
              (IdeleGroup.infiniteComponent w b ^
                (n : ℕ))⁻¹ := by
          simp only [u, map_mul, map_inv, map_pow]
        _ = 1 := by
           rw [hbInfComponent, hbInfPow]
           simp
    change IdeleGroup.infiniteComponent w u ∈
      m.localInfiniteCongruenceSubgroup w
    rw [huComponent]
    exact Subgroup.one_mem _
  have huFinite :
      u.2 ∈ RayClass.finiteCongruenceSubgroup m.finitePart := by
    rw [RayClass.mem_finiteCongruenceSubgroup_iff]
    intro v
    by_cases hv : v ∈ S
    · let vS : ↥S := ⟨v, hv⟩
      have huComponent :
          IdeleGroup.finiteComponent v u = 1 := by
        calc
          IdeleGroup.finiteComponent v u =
              IdeleGroup.finiteComponent v a *
                (IdeleGroup.finiteComponent v b ^
                  (n : ℕ))⁻¹ := by
            simp only [u, map_mul, map_inv, map_pow]
          _ = 1 := by
            change
              IdeleGroup.finiteComponent vS.1 a *
                (IdeleGroup.finiteComponent vS.1 b ^
                  (n : ℕ))⁻¹ = 1
            rw [hbFiniteComponent vS, hbFinitePow vS]
            simp
      change IdeleGroup.finiteComponent v u ∈
        RayClass.localHigherUnitGroup v (m.finitePart v)
      rw [huComponent]
      exact Subgroup.one_mem _
    · have hmv : m.finitePart v = 0 := by
        by_contra hmv
        exact hv (hS (Finsupp.mem_support_iff.mpr hmv))
      have hbComponent :
          IdeleGroup.finiteComponent v b = 1 := by
        exact
          IdeleGroup.finiteIdeleOfFinset_apply_notMem
            S bS v hv
      have huComponent :
          IdeleGroup.finiteComponent v u =
            IdeleGroup.finiteComponent v a := by
        simp only [u, map_mul, map_inv, map_pow,
          hbComponent, one_pow, inv_one, mul_one]
      change IdeleGroup.finiteComponent v u ∈
        RayClass.localHigherUnitGroup v (m.finitePart v)
      rw [hmv, RayClass.localHigherUnitGroup_zero,
        huComponent]
      exact ha'.2.2 v (by simpa only [Finset.union_empty] using hv)
  have huCongruence :
      u ∈ RayClass.Modulus.ideleCongruenceSubgroup m :=
    ⟨huInfinite, huFinite⟩
  have hquCongruence :
      q u ∈ RayClass.Modulus.congruenceSubgroup m := by
    exact
      ⟨u, Subgroup.mem_sup_left huCongruence, rfl⟩
  have hquH : q u ∈ H := by
    apply
      RayClass.modulusInsideClosedFiniteIndex_spec
        H hclosed
    simpa only [m] using hquCongruence
  have hbPowH : q (b ^ (n : ℕ)) ∈ H := by
    change q (b ^ H.index) ∈ H
    rw [map_pow]
    let : IsMulCommutative (IdeleClassGroup K) :=
      ⟨⟨fun x y => mul_comm x y⟩⟩
    let : H.Normal := H.normal_of_isMulCommutative
    exact H.pow_index_mem (q b)
  have haDecomposition :
      a = b ^ (n : ℕ) * u := by
    dsimp only [u]
    calc
      a = a *
          ((b ^ (n : ℕ)) * (b ^ (n : ℕ))⁻¹) := by
        simp
      _ = b ^ (n : ℕ) *
          (a * (b ^ (n : ℕ))⁻¹) := by
        ac_rfl
  rw [haDecomposition, map_mul]
  exact H.mul_mem hbPowH hquH

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Density.FrobeniusPower
section
open NumberField
open scoped Pointwise
noncomputable section
namespace Catalan.A3

lemma arithmeticFrob_nonzero_power_of_prime_centralizer
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime) (σ : L ≃ₐ[ℚ] L)
    (hne : σ ≠ 1) (hpow : σ ^ q = 1)
    (hcentral : ∀ τ : L ≃ₐ[ℚ] L, τ * σ = σ * τ → τ ^ q = 1)
    (ell : ℕ) (hell : ell.Prime) (P : Ideal (𝓞 L))
    (hσP : PreservesPrime σ P) (ρ : L ≃ₐ[ℚ] L) (hρ : IsArithmeticFrob ell P ρ) :
    ∃ a : ℕ, 0 < a ∧ a < q ∧ IsArithmeticFrob ell P (σ ^ a) := by
  classical
  let D := MulAction.stabilizer (L ≃ₐ[ℚ] L) P
  have hDρ : D = Subgroup.zpowers ρ := by
    ext τ
    exact (preservesPrime_iff_mem_stabilizer ℚ L τ P).symm.trans
      (preservesPrime_iff_mem_zpowers_of_arithmeticFrob L ell hell P ρ hρ τ)
  let instCyclicD : IsCyclic D := by
    rw [hDρ]
    infer_instance
  have hσD : σ ∈ D := (preservesPrime_iff_mem_stabilizer ℚ L σ P).mp hσP
  have hDσ : D = Subgroup.zpowers σ :=
    Catalan.GroupTheory.cyclic_subgroup_eq_zpowers_of_centralizer_exponent
      (L ≃ₐ[ℚ] L) q hq σ hne hpow hcentral D hσD
  have hρne : ρ ≠ 1 := by
    intro h
    apply hne
    simpa [hDρ, h] using hσD
  have hρD : ρ ∈ D := hDρ.symm ▸ Subgroup.mem_zpowers ρ
  have hρσ : ρ ∈ Subgroup.zpowers σ := hDσ ▸ hρD
  have horder : orderOf σ = q :=
    (hq.eq_one_or_self_of_dvd (orderOf σ) (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp hρσ)
  refine ⟨a, ?_, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro ha0
    apply hρne
    rw [← hea, ha0, pow_zero]
  · simpa only [horder] using Finset.mem_range.mp ha
  · simpa only [hea] using hρ

end Catalan.A3
end
end


-- Catalan.Thaine.PrimeUniformizer
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma prime_root_ramification_uniformizer
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (ell : ℕ) [Fact ell.Prime]
    (hdegree : Module.finrank F L = ell - 1)
    (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 F) ∈ v.asIdeal) (hbase : v.asIdeal.ramificationIdx ℤ = 1)
    (w : L) (hw : IsPrimitiveRoot w ell) :
    P.asIdeal.ramificationIdx (𝓞 F) = ell - 1 ∧
      emultiplicity P.asIdeal (Ideal.span {hw.toInteger - 1}) = 1 := by
  have hp : ell.Prime := Fact.out
  have hell2 : 2 ≤ ell := hp.two_le
  have instPrimeUniformNeEll : NeZero ell := ⟨hp.ne_zero⟩
  have instPrimeUniformFinite : FiniteDimensional F L := inferInstance
  have hellP : (ell : 𝓞 L) ∈ P.asIdeal := by
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver P.asIdeal v.asIdeal (ell : 𝓞 F)).mp hellv
  have hunder : P.asIdeal.under ℤ = Ideal.span {(ell : ℤ)} := by
    symm
    apply Ideal.IsMaximal.eq_of_le inferInstance
      (inferInstance : (P.asIdeal.under ℤ).IsPrime).ne_top
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change algebraMap ℤ (𝓞 L) (ell : ℤ) ∈ P.asIdeal
    simpa only [map_natCast] using hellP
  have instPrimeUniformOverInt : P.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) := ⟨hunder.symm⟩
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    IsGalois.card_aut_eq_finrank, hdegree] at hfund
  have hediv : P.asIdeal.ramificationIdx (𝓞 F) ∣ ell - 1 := by
    rw [← hfund]
    refine ⟨(v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L), ?_⟩
    ring
  have hele : P.asIdeal.ramificationIdx (𝓞 F) ≤ ell - 1 :=
    Nat.le_of_dvd (by omega) hediv
  have habs : P.asIdeal.ramificationIdx ℤ = P.asIdeal.ramificationIdx (𝓞 F) := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal P.asIdeal, hbase, one_mul]
  have hassoc : Associated ((hw.toInteger - 1) ^ (ell - 1)) (ell : 𝓞 L) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime ell hw
  have hmem : hw.toInteger - 1 ∈ P.asIdeal := by
    have hpow : (hw.toInteger - 1) ^ (ell - 1) ∈ P.asIdeal := by
      obtain ⟨c, hc⟩ := hassoc.symm.dvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ hellP
    exact (inferInstance : P.asIdeal.IsPrime).mem_of_pow_mem _ hpow
  have hPprime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot inferInstance
  have hJne : Ideal.span {hw.toInteger - 1} ≠ (0 : Ideal (𝓞 L)) := by
    change Ideal.span {hw.toInteger - 1} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hw.toInteger_isPrimitiveRoot.ne_one hp.one_lt
  have hfin : FiniteMultiplicity P.asIdeal (Ideal.span {hw.toInteger - 1}) :=
    FiniteMultiplicity.of_prime_left hPprime hJne
  have hpos : 0 < multiplicity P.asIdeal (Ideal.span {hw.toInteger - 1}) := by
    exact multiplicity_pos_of_dvd
      (by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact hmem)
      hfin
  have hspan : (Ideal.span {hw.toInteger - 1}) ^ (ell - 1) =
      Ideal.span {(ell : 𝓞 L)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact hassoc
  have hmult : multiplicity P.asIdeal (Ideal.span {(ell : 𝓞 L)}) =
      P.asIdeal.ramificationIdx ℤ := by
    rw [← Stickelberger.map_span_intCast_eq ell L]
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (Ideal.span {(ell : ℤ)}) P.asIdeal (by
        rw [Stickelberger.map_span_intCast_eq]
        exact Stickelberger.span_natCast_ne_bot ell L)).symm
  have heq : (ell - 1) * multiplicity P.asIdeal (Ideal.span {hw.toInteger - 1}) =
      P.asIdeal.ramificationIdx (𝓞 F) := by
    rw [← hfin.multiplicity_pow hPprime, hspan, hmult, habs]
  have hnpos : 0 < ell - 1 := by omega
  have hone : multiplicity P.asIdeal (Ideal.span {hw.toInteger - 1}) = 1 := by
    nlinarith
  refine ⟨?_, ?_⟩
  · simpa only [hone, mul_one] using heq.symm
  · rw [hfin.emultiplicity_eq_multiplicity, hone]
    rfl

end Catalan.Thaine
end
end


-- Catalan.Density.CyclicFunctional
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
noncomputable local instance instanceCyclicFunctional1KummerGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q)) := @kummerGalCommGroup

noncomputable local instance instanceCyclicFunctional2KummerGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q))) := @kummerGalModule


lemma unit_class_eq_zero_of_cyclic_functional (hp : 0 < p) (gamma : G p (F p))
    (tau : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (hcyc : Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial (ZMod q))
        (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
        (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
          (kummerFunctional p q tau))))
    (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q)
    (hz : ∀ g : G p (F p),
      kummerFunctional p q tau (UnitModule.unitRepresentation p (F p) q g z) = 0) :
    z = 0 := by
  let e : Additive (Msub p q ≃ₐ[Bsub p q] Msub p q) →ₗ[ZMod q] ZMod q :=
    (kummerPairing p q).flip z
  have hker : Submodule.span (ZMod q)
      (Set.range (fun rho : Msub p q ≃ₐ[ℚ] Msub p q =>
        Additive.ofMul (conjugateKummer p q hp rho tau))) ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨rho, rfl⟩
    change kummerFunctional p q (conjugateKummer p q hp rho tau) z = 0
    rw [kummerFunctional_conjugate_apply, hz, mul_zero]
  rw [kummer_conjugates_span p q hp gamma tau hcyc] at hker
  apply kummerFunctional_right_nondegenerate p q z
  intro sigma
  exact hker (show Additive.ofMul sigma ∈ (⊤ : Submodule (ZMod q) _) from trivial)

lemma unit_class_eq_zero_of_conjugate_cyclic_functional (hp : 0 < p) (gamma : G p (F p))
    (tau : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (hcyc : Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial (ZMod q))
        (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
        (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
          (kummerFunctional p q tau))))
    (rho : Msub p q ≃ₐ[ℚ] Msub p q)
    (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q)
    (hz : ∀ g : G p (F p),
      kummerFunctional p q (conjugateKummer p q hp rho tau)
        (UnitModule.unitRepresentation p (F p) q g z) = 0) : z = 0 := by
  apply unit_class_eq_zero_of_cyclic_functional p q hp gamma tau hcyc z
  intro g
  have h := hz (restrictToF p q hp rho * g)
  rw [kummerFunctional_conjugate_apply] at h
  have he : UnitModule.unitRepresentation p (F p) q (restrictToF p q hp rho)⁻¹
      (UnitModule.unitRepresentation p (F p) q (restrictToF p q hp rho * g) z) =
        UnitModule.unitRepresentation p (F p) q g z := by
    change (UnitModule.unitRepresentation p (F p) q (restrictToF p q hp rho)⁻¹ *
      UnitModule.unitRepresentation p (F p) q (restrictToF p q hp rho * g)) z = _
    rw [← map_mul, inv_mul_cancel_left]
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (cyclotomicScalar_ne_zero p q rho)

end Catalan.A3
end
end


-- Catalan.Thaine.InvariantPrincipal
section
open NumberField
open scoped Pointwise
noncomputable section
namespace Catalan.Thaine

lemma principal_ideal_fixed_of_integral_coboundary
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (tau : L ≃ₐ[F] L) (eta : (𝓞 L)ˣ) (alpha : 𝓞 L)
    (heq : A3.integralAut tau alpha = (eta : 𝓞 L) * alpha) :
    Ideal.map (A3.integralAut tau).toRingHom (Ideal.span {alpha}) = Ideal.span {alpha} := by
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {A3.integralAut tau alpha} = Ideal.span {alpha}
  rw [heq, Ideal.span_singleton_mul_left_unit eta.isUnit]

lemma principal_ideal_fixed_of_cyclic_coboundary
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (tau : L ≃ₐ[F] L) (hgen : ∀ sigma : L ≃ₐ[F] L, sigma ∈ Subgroup.zpowers tau)
    (eta : (𝓞 L)ˣ) (alpha : 𝓞 L)
    (heq : A3.integralAut tau alpha = (eta : 𝓞 L) * alpha)
    (sigma : L ≃ₐ[F] L) :
    Ideal.map (A3.integralAut sigma).toRingHom (Ideal.span {alpha}) = Ideal.span {alpha} := by
  let S := MulAction.stabilizer (L ≃ₐ[F] L) (Ideal.span {alpha})
  have htau : tau ∈ S := by
    change Ideal.map (A3.integralAut tau).toRingHom (Ideal.span {alpha}) = Ideal.span {alpha}
    exact principal_ideal_fixed_of_integral_coboundary F L tau eta alpha heq
  have hsigma : sigma ∈ S := (Subgroup.zpowers_le.mpr htau) (hgen sigma)
  exact hsigma

lemma principal_multiplicity_constant_of_cyclic_coboundary
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (tau : L ≃ₐ[F] L) (hgen : ∀ sigma : L ≃ₐ[F] L, sigma ∈ Subgroup.zpowers tau)
    (eta : (𝓞 L)ˣ) (alpha : 𝓞 L)
    (heq : A3.integralAut tau alpha = (eta : 𝓞 L) * alpha)
    (sigma : L ≃ₐ[F] L) (P : Ideal (𝓞 L)) :
    emultiplicity (Ideal.map (A3.integralAut sigma).toRingHom P) (Ideal.span {alpha}) =
      emultiplicity P (Ideal.span {alpha}) := by
  have h := Stickelberger.emultiplicity_ideal_map (A3.integralAut sigma) P (Ideal.span {alpha})
  change emultiplicity (Ideal.map (A3.integralAut sigma).toRingHom P)
      (Ideal.map (A3.integralAut sigma).toRingHom (Ideal.span {alpha})) =
        emultiplicity P (Ideal.span {alpha}) at h
  rw [principal_ideal_fixed_of_cyclic_coboundary F L tau hgen eta alpha heq sigma] at h
  exact h

end Catalan.Thaine
end
end


-- Catalan.Thaine.LocalExponent
section
noncomputable section
namespace Catalan.Thaine

lemma residue_coboundary_of_uniformizer_decomposition
    (R K k : Type*) [CommRing R] [IsDomain R] [Field K] [Field k]
    [Algebra R K] [IsFractionRing R K]
    (tau : R ≃+* R) (sigma : K ≃+* K)
    (hcompat : ∀ x : R, sigma (algebraMap R K x) = algebraMap R K (tau x))
    (red : R →+* k) (hinertia : ∀ x : R, red (tau x) = red x)
    (pi : R) (hpi : pi ≠ 0) (t u eta : Rˣ)
    (hpi_action : tau pi = (t : R) * pi) (alpha : K) (n : ℤ)
    (halpha : alpha = algebraMap R K (u : R) * (algebraMap R K pi) ^ n)
    (heta : sigma alpha = algebraMap R K (eta : R) * alpha) :
    red (eta : R) = (red (t : R)) ^ n := by
  have hpiK : algebraMap R K pi ≠ 0 := by
    intro h
    apply hpi
    apply IsFractionRing.injective R K
    simpa only [map_zero] using h
  have hfield : algebraMap R K (tau (u : R)) * (algebraMap R K (t : R)) ^ n =
      algebraMap R K (eta : R) * algebraMap R K (u : R) := by
    apply mul_right_cancel₀ (zpow_ne_zero n hpiK)
    have h := heta
    simp only [halpha, map_mul, map_zpow₀, hcompat, hpi_action, mul_zpow] at h
    simpa only [mul_assoc] using h
  have htK : algebraMap R K ((t ^ n : Rˣ) : R) = (algebraMap R K (t : R)) ^ n :=
    ((algebraMap R K).toMonoidHom.comp (Units.coeHom R)).map_zpow t n
  have hR : tau (u : R) * ((t ^ n : Rˣ) : R) = (eta : R) * (u : R) := by
    apply IsFractionRing.injective R K
    simpa only [map_mul, htK] using hfield
  have htred : red ((t ^ n : Rˣ) : R) = (red (t : R)) ^ n :=
    (red.toMonoidHom.comp (Units.coeHom R)).map_zpow t n
  have hred : red (u : R) * (red (t : R)) ^ n = red (eta : R) * red (u : R) := by
    simpa only [map_mul, hinertia, htred] using congrArg red hR
  have hune : red (u : R) ≠ 0 := (Units.map red.toMonoidHom u).ne_zero
  apply mul_right_cancel₀ hune
  exact hred.symm.trans (mul_comm _ _)

end Catalan.Thaine
end
end


-- Catalan.Thaine.InvariantFiber
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma multiplicity_eq_of_invariant_same_fiber
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (I : Ideal (𝓞 L))
    (hIinv : ∀ sigma : L ≃ₐ[F] L,
      Ideal.map (A3.integralAut sigma).toRingHom I = I)
    (v : HeightOneSpectrum (𝓞 F)) (P Q : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal] [Q.asIdeal.LiesOver v.asIdeal] :
    multiplicity P.asIdeal I = multiplicity Q.asIdeal I := by
  classical
  by_cases hIbot : I = ⊥
  · subst I
    simp
  · let instIdealAction : MulSemiringAction (Gal(L/F)) (Ideal (𝓞 L)) :=
      Ideal.pointwiseMulSemiringAction
    obtain ⟨sigma, hsmul⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P.asIdeal Q.asIdeal (Gal(L/F))
    have hmapP : Ideal.map (A3.integralAut sigma).toRingHom P.asIdeal = Q.asIdeal := by
      rw [Ideal.pointwise_smul_def] at hsmul
      change Ideal.map (MulSemiringAction.toRingHom (Gal(L/F)) (𝓞 L) sigma) P.asIdeal =
        Q.asIdeal at hsmul
      simpa only [show MulSemiringAction.toRingHom (Gal(L/F)) (𝓞 L) sigma =
        (A3.integralAut sigma).toRingHom from rfl] using hsmul
    have hIinv' : Ideal.map (A3.integralAut sigma).toRingHom I = I := hIinv sigma
    have hemult : emultiplicity Q.asIdeal I = emultiplicity P.asIdeal I := by
      calc
        emultiplicity Q.asIdeal I =
            emultiplicity (Ideal.map (A3.integralAut sigma).toRingHom P.asIdeal) I := by
          rw [← hmapP]
        _ = emultiplicity (Ideal.map (A3.integralAut sigma).toRingHom P.asIdeal)
              (Ideal.map (A3.integralAut sigma).toRingHom I) :=
          congrArg (emultiplicity (Ideal.map (A3.integralAut sigma).toRingHom P.asIdeal))
            hIinv'.symm
        _ = emultiplicity P.asIdeal I :=
          Catalan.Stickelberger.emultiplicity_ideal_map (A3.integralAut sigma) P.asIdeal I
    have hfinP : FiniteMultiplicity P.asIdeal I :=
      FiniteMultiplicity.of_prime_left P.prime hIbot
    have hfinQ : FiniteMultiplicity Q.asIdeal I :=
      FiniteMultiplicity.of_prime_left Q.prime hIbot
    apply Nat.cast_injective (R := ℕ∞)
    calc
      (multiplicity P.asIdeal I : ℕ∞) = emultiplicity P.asIdeal I :=
        hfinP.emultiplicity_eq_multiplicity.symm
      _ = emultiplicity Q.asIdeal I := hemult.symm
      _ = (multiplicity Q.asIdeal I : ℕ∞) := hfinQ.emultiplicity_eq_multiplicity

end Catalan.Thaine
end
end


-- Catalan.Thaine.ClassFactorization
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

lemma class_power_eq_finsum_multiplicity
    (F : Type*) [Field F] [NumberField F] (q : ℕ)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    UnitQuotient.powerClass q (ClassGroup.mk F (idealUnit F I hI)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        multiplicity v.asIdeal I •
          UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v)) := by
  classical
  have hfinite : Function.HasFiniteSupport
      (fun v : HeightOneSpectrum (𝓞 F) => multiplicity v.asIdeal I) := by
    apply (Ideal.finite_factors hI).subset
    intro v hv
    by_contra hnot
    exact hv (multiplicity_eq_zero_of_not_dvd hnot)
  let s : Finset (HeightOneSpectrum (𝓞 F)) := hfinite.toFinset
  have hzero (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ s) :
      multiplicity v.asIdeal I = 0 := by
    by_contra hne
    exact hv (hfinite.mem_toFinset.mpr hne)
  have hprodSupport : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆ s := by
    intro v hv
    by_contra hvs
    exact hv (by dsimp only; rw [hzero v hvs, pow_zero])
  have hprod : (∏ v ∈ s, v.asIdeal ^ multiplicity v.asIdeal I) = I :=
    (finprod_eq_prod_of_mulSupport_subset _ hprodSupport).symm.trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity hI)
  have hprodUnits : idealUnit F I hI =
      ∏ v ∈ s, (FractionalIdealGroup.prime v) ^ multiplicity v.asIdeal I := by
    apply Units.ext
    rw [coe_idealUnit, Units.coe_prod]
    change (I : FracIdeal F) =
      ∏ v ∈ s, (v.asIdeal : FracIdeal F) ^ multiplicity v.asIdeal I
    have hmap := congrArg (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F) hprod
    simpa only [map_prod, map_pow, FractionalIdeal.coeIdealHom_apply] using hmap.symm
  have hsumSupport : Function.support
      (fun v : HeightOneSpectrum (𝓞 F) => multiplicity v.asIdeal I •
        UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))) ⊆ s := by
    intro v hv
    by_contra hvs
    exact hv (by dsimp only; rw [hzero v hvs, zero_nsmul])
  let h : FracIdealUnit F →* (ClassGroup (𝓞 F) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 F)) q) :=
    (QuotientGroup.mk' (UnitQuotient.qPowers (ClassGroup (𝓞 F)) q)).comp (ClassGroup.mk F)
  have hclasses := congrArg (fun J : FracIdealUnit F => Additive.ofMul (h J)) hprodUnits
  rw [finsum_eq_sum_of_support_subset _ hsumSupport]
  simpa only [map_prod, map_pow, ofMul_prod, ofMul_pow, h, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, UnitQuotient.powerClass] using hclasses

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrincipalClassRelation
section
open NumberField IsDedekindDomain
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Catalan.Thaine

lemma multiplicity_hasFiniteSupport
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    Function.HasFiniteSupport (fun v : HeightOneSpectrum R => multiplicity v.asIdeal I) := by
  apply (Ideal.finite_factors hI).subset
  intro v hv
  exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hv)

lemma principal_class_finsum_eq_zero
    (F : Type*) [Field F] [NumberField F] (q : ℕ)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hprincipal : I.IsPrincipal) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal I •
        UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))) = 0 := by
  rw [← class_power_eq_finsum_multiplicity F q I hI]
  have hclass : ClassGroup.mk F (idealUnit F I hI) = 1 := by
    unfold idealUnit
    rw [ClassGroup.mk_mk0]
    exact (ClassGroup.mk0_eq_one_iff _).mpr hprincipal
  rw [hclass]
  rfl

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrimeNormProduct
section
open NumberField IsDedekindDomain
open scoped BigOperators Pointwise
noncomputable section
namespace Catalan.Thaine

private lemma prod_smul_eq_orbit_pow
    (G X M : Type*) [Group G] [Fintype G] [MulAction G X] [CommMonoid M]
    (x : X) (f : X → M) :
    (∏ g : G, f (g • x)) =
      ∏ᶠ y : MulAction.orbit G x, f y.val ^ Nat.card (MulAction.stabilizer G x) := by
  classical
  let instWeightedOrbitFintype : Fintype (MulAction.orbit G x) :=
    (Finite.finite_mulAction_orbit (M := G) x).fintype
  let o : G → MulAction.orbit G x := fun g => ⟨g • x, MulAction.mem_orbit _ _⟩
  have hcard (y : MulAction.orbit G x) :
      Fintype.card {g : G // o g = y} = Nat.card (MulAction.stabilizer G x) := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp y.property
    let e : {h : G // o h = y} ≃ MulAction.stabilizer G x :=
      { toFun := fun h => ⟨g⁻¹ * h.val, by
          apply MulAction.mem_stabilizer_iff.mpr
          have hh := congrArg Subtype.val h.property
          change h.val • x = y.val at hh
          rw [mul_smul, hh, ← hg, inv_smul_smul]⟩
        invFun := fun h => ⟨g * h.val, by
          apply Subtype.ext
          change (g * h.val) • x = y.val
          rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.property, hg]⟩
        left_inv := by intro h; apply Subtype.ext; simp
        right_inv := by intro h; apply Subtype.ext; simp }
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  rw [finprod_eq_prod_of_fintype]
  calc
    (∏ g : G, f (g • x)) =
        ∏ y : MulAction.orbit G x, ∏ _h : {g : G // o g = y}, f y.val :=
      (Fintype.prod_fiberwise' o (fun y => f y.val)).symm
    _ = ∏ y : MulAction.orbit G x, f y.val ^ Nat.card (MulAction.stabilizer G x) := by
      apply Finset.prod_congr rfl
      intro y hy
      rw [Finset.prod_const, Finset.card_univ, hcard y]

lemma galois_prime_norm_product
    (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (v : HeightOneSpectrum (𝓞 F)) :
    (∏ᶠ g : F ≃ₐ[ℚ] F, Ideal.map (A3.integralAut g).toRingHom v.asIdeal) =
      Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.relNorm ℤ v.asIdeal) := by
  classical
  let G := F ≃ₐ[ℚ] F
  let instPrimeNormGalFintype : Fintype G := Fintype.ofFinite _
  let r : Ideal ℤ := v.asIdeal.under ℤ
  have instPrimeNormBaseMax : r.IsMaximal := inferInstance
  have instPrimeNormOver : v.asIdeal.LiesOver r := inferInstance
  have hrne : r ≠ ⊥ := Ideal.under_ne_bot ℤ v.ne_bot
  let instPrimeNormBaseQuotFinite : Finite (ℤ ⧸ r) :=
    Ring.HasFiniteQuotients.finiteQuotient hrne
  let instPrimeNormFiberFintype : Fintype (r.primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver r).fintype
  have horbit : MulAction.orbit G v.asIdeal = r.primesOver (𝓞 F) :=
    Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 F) G r v.asIdeal
  have hstab : Nat.card (MulAction.stabilizer G v.asIdeal) =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
    rw [Ideal.card_stabilizer_eq (G := G) r v.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx r v.asIdeal G,
      Ideal.inertiaDegIn_eq_inertiaDeg r v.asIdeal G]
  have he (Q : r.primesOver (𝓞 F)) : Q.1.ramificationIdx ℤ = v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_eq_of_isGaloisGroup r Q.1 v.asIdeal G
  have hmap : Ideal.map (algebraMap ℤ (𝓞 F)) r =
      ∏ Q : r.primesOver (𝓞 F), Q.1 ^ Q.1.ramificationIdx ℤ := by
    exact (Ideal.map_algebraMap_eq_finsetProd_pow hrne).trans
      (Finset.prod_set_coe (f := fun Q : Ideal (𝓞 F) => Q ^ Q.ramificationIdx ℤ)
        (r.primesOver (𝓞 F))).symm
  have hnorm : Ideal.relNorm ℤ v.asIdeal = r ^ v.asIdeal.inertiaDeg ℤ :=
    Ideal.relNorm_eq_pow_of_isMaximal v.asIdeal r
  have hsmul (g : G) : Ideal.map (A3.integralAut g).toRingHom v.asIdeal = g • v.asIdeal := by
    rw [Ideal.pointwise_smul_def]
    rfl
  calc
    (∏ᶠ g : F ≃ₐ[ℚ] F, Ideal.map (A3.integralAut g).toRingHom v.asIdeal) =
        ∏ g : G, g • v.asIdeal := by
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_congr rfl (fun g hg => hsmul g)
    _ = ∏ᶠ Q : MulAction.orbit G v.asIdeal,
        Q.1 ^ Nat.card (MulAction.stabilizer G v.asIdeal) :=
      prod_smul_eq_orbit_pow G (Ideal (𝓞 F)) (Ideal (𝓞 F)) v.asIdeal id
    _ = ∏ᶠ Q : r.primesOver (𝓞 F),
        Q.1 ^ (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) := by rw [horbit, hstab]
    _ = (∏ Q : r.primesOver (𝓞 F), Q.1 ^ Q.1.ramificationIdx ℤ) ^
        v.asIdeal.inertiaDeg ℤ := by
      rw [finprod_eq_prod_of_fintype, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro Q hQ
      rw [he Q, pow_mul]
    _ = (Ideal.map (algebraMap ℤ (𝓞 F)) r) ^ v.asIdeal.inertiaDeg ℤ := by rw [hmap]
    _ = Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.relNorm ℤ v.asIdeal) := by rw [hnorm, Ideal.map_pow]

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrimeClassSpan
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma prime_class_span_top
    (F : Type*) [Field F] [NumberField F] (q : ℕ) :
    Submodule.span (ZMod q)
      (Set.range (fun v : HeightOneSpectrum (𝓞 F) =>
        UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v)))) = ⊤ := by
  classical
  let W := Submodule.span (ZMod q)
    (Set.range (fun v : HeightOneSpectrum (𝓞 F) =>
      UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))))
  change W = ⊤
  apply top_unique
  intro x _
  induction x using QuotientGroup.induction_on with
  | _ c =>
    change UnitQuotient.powerClass q c ∈ W
    obtain ⟨I, hIc⟩ := ClassGroup.mk0_surjective (R := 𝓞 F) c
    have hI : (I : Ideal (𝓞 F)) ≠ ⊥ :=
      mem_nonZeroDivisors_iff_ne_zero.mp I.property
    have hclass : ClassGroup.mk F (idealUnit F (I : Ideal (𝓞 F)) hI) = c := by
      unfold idealUnit
      rw [ClassGroup.mk_mk0]
      exact hIc
    rw [← hclass, class_power_eq_finsum_multiplicity F q (I : Ideal (𝓞 F)) hI]
    have hfinite : Function.HasFiniteSupport
        (fun v : HeightOneSpectrum (𝓞 F) => multiplicity v.asIdeal (I : Ideal (𝓞 F)) •
          UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))) := by
      apply (multiplicity_hasFiniteSupport (𝓞 F) (I : Ideal (𝓞 F)) hI).subset
      intro v hv hzero
      apply hv
      dsimp only at hzero ⊢
      rw [hzero, zero_nsmul]
    rw [finsum_eq_sum _ hfinite]
    apply W.sum_mem
    intro v _
    simpa only [Nat.cast_smul_eq_nsmul] using
      W.smul_mem (multiplicity v.asIdeal (I : Ideal (𝓞 F)) : ZMod q)
        (Submodule.subset_span ⟨v, rfl⟩)

end Catalan.Thaine
end
end


-- Catalan.Thaine.ClassNorm
section
open NumberField IsDedekindDomain
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Catalan.Thaine

local instance classNormGalFintype (F : Type*) [Field F] [NumberField F] :
    Fintype (F ≃ₐ[ℚ] F) := Fintype.ofFinite _

lemma classRepresentation_norm_prime_eq_zero
    (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (q : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (∑ᶠ g : F ≃ₐ[ℚ] F, classRepresentation F q g
      (UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v)))) = 0 := by
  classical
  let J : Ideal (𝓞 F) := Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.relNorm ℤ v.asIdeal)
  have hJ : J ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot
    (Ideal.relNorm_eq_bot_iff.not.mpr v.ne_bot)
  have hJprincipal : J.IsPrincipal := by
    change (Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.relNorm ℤ v.asIdeal)).IsPrincipal
    rw [Ideal.relNorm_int, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hprime : FractionalIdealGroup.prime v = idealUnit F v.asIdeal v.ne_bot := by
    apply Units.ext
    rfl
  have hprod : (∏ g : F ≃ₐ[ℚ] F, idealAct F g (FractionalIdealGroup.prime v)) =
      idealUnit F J hJ := by
    apply Units.ext
    rw [Units.coe_prod, coe_idealUnit]
    have h := congrArg (FractionalIdeal.coeIdealHom (𝓞 F)⁰ F)
      (galois_prime_norm_product F v)
    rw [finprod_eq_prod_of_fintype, map_prod] at h
    calc
      _ = ∏ g : F ≃ₐ[ℚ] F,
          ((Ideal.map (A3.integralAut g).toRingHom v.asIdeal : Ideal (𝓞 F)) : FracIdeal F) := by
        apply Finset.prod_congr rfl
        intro g _
        rw [hprime]
        exact idealAct_idealUnit F g v.asIdeal v.ne_bot
      _ = (J : FracIdeal F) := h
  have hclassJ : ClassGroup.mk F (idealUnit F J hJ) = 1 := by
    unfold idealUnit
    rw [ClassGroup.mk_mk0]
    exact (ClassGroup.mk0_eq_one_iff _).mpr hJprincipal
  have hprodClass : (∏ g : F ≃ₐ[ℚ] F,
      ClassGroup.mk F (idealAct F g (FractionalIdealGroup.prime v))) = 1 := by
    rw [← map_prod, hprod, hclassJ]
  let f : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 F)) q :=
    QuotientGroup.mk' _
  have hzero := congrArg (fun c : ClassGroup (𝓞 F) => Additive.ofMul (f c)) hprodClass
  rw [finsum_eq_sum_of_fintype]
  simp_rw [classRepresentation_powerClass, ordinaryClassAction_mk]
  simpa only [map_prod, map_one, ofMul_prod, ofMul_one, f, QuotientGroup.mk'_apply,
    UnitQuotient.powerClass] using hzero

lemma classRepresentation_norm_eq_zero
    (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (q : ℕ) (z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q) :
    (∑ᶠ g : F ≃ₐ[ℚ] F, classRepresentation F q g z) = 0 := by
  let T : Module.End (ZMod q) (UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q) :=
    ∑ g : F ≃ₐ[ℚ] F, classRepresentation F q g
  have hker : ⊤ ≤ LinearMap.ker T := by
    rw [← prime_class_span_top F q]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change T (UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))) = 0
    simpa only [T, LinearMap.sum_apply, finsum_eq_sum_of_fintype] using
      classRepresentation_norm_prime_eq_zero F q v
  have hz : T z = 0 := hker (Submodule.mem_top : z ∈ (⊤ : Submodule (ZMod q) _))
  simpa only [T, LinearMap.sum_apply, finsum_eq_sum_of_fintype] using hz

lemma classRepresentation_groupNorm_eq_zero
    (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (q : ℕ) (z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q) :
    (classRepresentation F q).asAlgebraHom
      (UnitReduction.groupNorm (ZMod q) (F ≃ₐ[ℚ] F)) z = 0 := by
  simpa only [UnitReduction.groupNorm, map_sum, Representation.asAlgebraHom_single_one,
    LinearMap.sum_apply, finsum_eq_sum_of_fintype] using classRepresentation_norm_eq_zero F q z

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrimaryLocalization
section
noncomputable section
namespace Catalan.Thaine

def primaryDenominators (A : Type*) [CommRing A] (q : ℕ) : Submonoid A :=
  (IsUnit.submonoid (UnitQuotient.ModSquare A q)).comap
    (Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A))).toMonoidHom ⊓ nonZeroDivisors A

def primaryLocalization
    (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (q : ℕ) : Subalgebra A K :=
  Localization.subalgebra.ofField K (primaryDenominators A q) inf_le_right

local instance primaryLocalizationIsLocalization
    (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (q : ℕ) :
    IsLocalization (primaryDenominators A q) (primaryLocalization A K q) :=
  Localization.subalgebra.isLocalization_ofField K (primaryDenominators A q) inf_le_right

local instance primaryLocalizationClosed
    (A K : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
    [Algebra A K] [IsFractionRing A K] (q : ℕ) :
    IsIntegrallyClosed (primaryLocalization A K q) :=
  isIntegrallyClosed_of_isLocalization (primaryLocalization A K q)
    (primaryDenominators A q) inf_le_right

def primaryLocalizationResidue
    (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (q : ℕ) :
    primaryLocalization A K q →+* UnitQuotient.ModSquare A q :=
  IsLocalization.lift (M := primaryDenominators A q)
    (S := primaryLocalization A K q)
    (g := Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)))
    (fun y => y.property.1)

lemma primaryLocalizationResidue_algebraMap
    (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (q : ℕ) (a : A) :
    primaryLocalizationResidue A K q (algebraMap A (primaryLocalization A K q) a) =
      Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) a := by
  unfold primaryLocalizationResidue
  exact IsLocalization.lift_eq _ a

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrimaryLocalizedPowers
section
open NumberField
noncomputable section
namespace Catalan.Thaine
noncomputable local instance instancePrimaryLocalizedPowers1PrimaryLocalizationIsLocalization.{u_1, u_2} :
    ∀ (A : Type u_1) (K : Type u_2) [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : Field K] [inst_3 : Algebra A K] [inst_4 : IsFractionRing A K] (q : ℕ), IsLocalization (Catalan.Thaine.primaryDenominators A q) ↥(Catalan.Thaine.primaryLocalization A K q) := @primaryLocalizationIsLocalization


lemma exists_primary_localized_upow
    (p q : ℕ) (K : Type*) [Field K] [NumberField K]
    (a : Kˣ) (s : 𝓞 K) (hs : (s : K) = (a : K))
    (hsmod : ∀ g : G p K, (q : 𝓞 K) ^ 2 ∣ integerAut K g s - 1)
    (Theta : R p K) :
    ∃ v : (primaryLocalization (𝓞 K) K q)ˣ,
      Units.map (algebraMap (primaryLocalization (𝓞 K) K q) K).toMonoidHom v = upow p K a Theta ∧
      Units.map (primaryLocalizationResidue (𝓞 K) K q).toMonoidHom v = 1 := by
  let L := primaryLocalization (𝓞 K) K q
  let j := Units.map (algebraMap L K).toMonoidHom
  let r := Units.map (primaryLocalizationResidue (𝓞 K) K q).toMonoidHom
  have hs0 : s ≠ 0 := by
    intro hzero
    apply a.ne_zero
    rw [← hs, hzero]
    rfl
  have hgen (g : G p K) : ∃ v : Lˣ, j v = actUnit p K g a ∧ r v = 1 := by
    have hg0 : integerAut K g s ≠ 0 := by
      intro hz
      apply hs0
      apply (integerAut K g).injective
      simpa only [map_zero] using hz
    have hgmod : Ideal.Quotient.mk (Ideal.span ({(q : 𝓞 K) ^ 2} : Set (𝓞 K)))
        (integerAut K g s) = 1 := by
      have heq := (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (integerAut K g s) (1 : 𝓞 K)).mpr
        (Ideal.mem_span_singleton.mpr (hsmod g))
      simpa only [map_one] using heq
    have hgS : integerAut K g s ∈ primaryDenominators (𝓞 K) q := by
      constructor
      · change IsUnit (Ideal.Quotient.mk
          (Ideal.span ({(q : 𝓞 K) ^ 2} : Set (𝓞 K))) (integerAut K g s))
        rw [hgmod]
        exact isUnit_one
      · exact mem_nonZeroDivisors_iff_ne_zero.mpr hg0
    have hunit := IsLocalization.map_units L ⟨integerAut K g s, hgS⟩
    refine ⟨hunit.unit, ?_, ?_⟩
    · apply Units.ext
      change algebraMap L K (hunit.unit : L) = g (a : K)
      rw [hunit.unit_spec, ← IsScalarTower.algebraMap_apply (𝓞 K) L K]
      change g (s : K) = g (a : K)
      rw [hs]
    · apply Units.ext
      change primaryLocalizationResidue (𝓞 K) K q (hunit.unit : L) = 1
      rw [hunit.unit_spec, primaryLocalizationResidue_algebraMap, hgmod]
  change ∃ v : Lˣ, j v = upow p K a Theta ∧ r v = 1
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · refine ⟨1, ?_, ?_⟩
    · rw [map_one, upow_zero]
    · exact map_one r
  · intro A B hA hB
    obtain ⟨vA, hAj, hAr⟩ := hA
    obtain ⟨vB, hBj, hBr⟩ := hB
    refine ⟨vA * vB, ?_, ?_⟩
    · rw [map_mul, hAj, hBj, upow_add]
    · rw [map_mul, hAr, hBr, one_mul]
  · intro g m
    obtain ⟨v, hvj, hvr⟩ := hgen g
    refine ⟨v ^ m, ?_, ?_⟩
    · rw [map_zpow, hvj, upow_single]
    · rw [map_zpow, hvr, one_zpow]

end Catalan.Thaine
end
end


-- Catalan.Thaine.RawPiCircularPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma raw_pi_circular_power
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (pi : Kˣ) (hpi : (pi : K) = 1 - ζ p K)
    (Theta : R p K) (hw : (q : ℤ) ∣ weight p K Theta) :
    ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧ ∃ b : Kˣ,
      upow p K pi Theta = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q := by
  classical
  have hp : p.Prime := Fact.out
  let j : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hratio (g : G p K) : ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧
      actUnit p K g pi = j c * pi := by
    obtain ⟨a, rfl⟩ := (σ_bijective p K).surjective g
    obtain ⟨c, hc⟩ := Circular.exists_ratio_unit p K a 1
    refine ⟨c, Subgroup.subset_closure (Or.inr ⟨a, 1, hc⟩), ?_⟩
    apply Units.ext
    change σ p K a (pi : K) = ((c : 𝓞 K) : K) * (pi : K)
    rw [hpi, map_sub, map_one, σ_apply_ζ, hc]
    simp only [Units.val_one, ZMod.val_one'' hp.ne_one, pow_one]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.one_lt).symm)).symm
  have hfactor : ∀ Psi : R p K, ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧
      upow p K pi Psi = j c * pi ^ weight p K Psi := by
    intro Psi
    refine MonoidAlgebra.induction_linear Psi ?_ ?_ ?_
    · refine ⟨1, (Circular.circularUnits p K).one_mem, ?_⟩
      simp only [upow_zero, weight_zero, map_one, zpow_zero, mul_one]
    · intro A B hA hB
      obtain ⟨c, hc, hca⟩ := hA
      obtain ⟨d, hd, hdb⟩ := hB
      refine ⟨c * d, (Circular.circularUnits p K).mul_mem hc hd, ?_⟩
      rw [upow_add, hca, hdb, map_mul, weight_add, zpow_add]
      ac_rfl
    · intro g m
      obtain ⟨c, hc, hcg⟩ := hratio g
      refine ⟨c ^ m, (Circular.circularUnits p K).zpow_mem hc m, ?_⟩
      have hweight : weight p K (MonoidAlgebra.single g m) = m :=
        Finsupp.sum_single_index rfl
      rw [upow_single, hcg, hweight, map_zpow, mul_zpow]
  obtain ⟨c, hc, hdecomp⟩ := hfactor Theta
  obtain ⟨k, hk⟩ := hw
  refine ⟨c, hc, pi ^ k, ?_⟩
  rw [hdecomp, hk, mul_comm (q : ℤ) k, zpow_mul, zpow_natCast]

end Catalan.Thaine
end
end

