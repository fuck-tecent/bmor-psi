import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book074Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book075AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book077AlgebraicNumberTheory

-- GaloisCohomology.Kummer.Concrete.KummerCorrespondenceFormula
section
noncomputable section

namespace KummerTheory

open scoped IsMulCommutative

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

theorem kummerRadicalExtension_internalRoots_adjoin_eq_top
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    IntermediateField.adjoin K
      (kummerRootSet
        (K := K)
        (Omega := kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1)
        n Delta.1) = ⊤ := by
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  let R : IntermediateField K E := IntermediateField.adjoin K
    (kummerRootSet (K := K) (Omega := E) n Delta.1)
  apply top_unique
  intro x _
  have hall : ∀ y : Omega, ∀ hy : y ∈ E, (⟨y, hy⟩ : E) ∈ R := by
    intro y hy
    change y ∈ IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta.1) at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem beta hbeta =>
        apply IntermediateField.subset_adjoin K
        obtain ⟨a, ha⟩ := hbeta
        refine ⟨a, ?_⟩
        apply Subtype.ext
        exact ha
    | algebraMap a => exact R.algebraMap_mem a
    | add x y hx hy ihx ihy => exact R.add_mem ihx ihy
    | inv x hx ihx => exact R.inv_mem ihx
    | mul x y hx hy ihx ihy => exact R.mul_mem ihx ihy
  exact hall x.1 x.property

def restrictedKummerTransposeMulEquivOfAdjoin
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    Gal(L/K) ≃*
      (RestrictedRadicalQuotient n Delta →*
        nthRootsSubgroup L (n : ℕ)) := by
  let t₀ := restrictedKummerTranspose n hmu Delta hDelta
  have ht₀ : Function.Injective t₀ :=
    restrictedKummerTranspose_injective_of_adjoin
      n hmu Delta hDelta hgenerate
  have hcomm : ∀ sigma tau : Gal(L/K), sigma * tau = tau * sigma := by
    intro sigma tau
    apply ht₀
    rw [map_mul, map_mul, mul_comm]
  letI : IsMulCommutative Gal(L/K) :=
    { is_comm := ⟨hcomm⟩ }
  letI : CommGroup Gal(L/K) := by infer_instance
  let t := restrictedKummerTranspose n hmu Delta hDelta
  have ht : Function.Injective t :=
    restrictedKummerTranspose_injective_of_adjoin
      n hmu Delta hDelta hgenerate
  have hexponent : ∀ sigma : Gal(L/K), sigma ^ (n : ℕ) = 1 := by
    intro sigma
    apply ht
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro q
    apply Subtype.ext
    exact (t sigma q).2
  let e := restrictedKummerCharacterMulEquivOfAdjoin
    n hmu Delta hDelta hgenerate
  exact transposeCharacterMulEquiv
    (K := K) (L := L) (G := Gal(L/K))
    (R := RestrictedRadicalQuotient n Delta)
    n hmu hexponent e

theorem exists_pairing_element_matching_finset
    {G R L : Type*} [Field L] [Algebra K L]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [CommGroup R]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hRexponent : ∀ r : R, r ^ (n : ℕ) = 1)
    (f : R →* (G →* DiscreteNthRootsSubgroup L (n : ℕ)))
    (t : G →* (R →* DiscreteNthRootsSubgroup L (n : ℕ)))
    (hpair : ∀ g r, t g r = f r g)
    (hf : Function.Injective f)
    (hcontinuous : ∀ r,
      Continuous (fun g : G => f r g))
    (S : Finset R)
    (chi : R →* DiscreteNthRootsSubgroup L (n : ℕ)) :
    ∃ g : G, ∀ r ∈ S, t g r = chi r := by
  let H : Subgroup G := ⨅ r : S, MonoidHom.ker (f r.1)
  have hHopen : IsOpen (H : Set G) := by
    dsimp only [H]
    rw [Subgroup.coe_iInf]
    change IsOpen (⋂ r : S, (MonoidHom.ker (f r.1) : Set G))
    apply isOpen_iInter_of_finite
    intro r
    rw [MonoidHom.coe_ker]
    exact (isOpen_discrete ({1} :
      Set (DiscreteNthRootsSubgroup L (n : ℕ)))).preimage
        (hcontinuous r.1)
  let : H.Normal := H.normal_of_isMulCommutative
  let Q := G ⧸ H
  let : Finite Q := H.quotient_finite_of_isOpen hHopen
  let R0 := Subgroup.closure (S : Set R)
  have hR0exponent : ∀ r : R0, r ^ (n : ℕ) = 1 := by
    intro r
    apply Subtype.ext
    exact hRexponent r.1
  let : Finite R0 := CommGroup.finite_of_fg_isMulTorsion (G := R0) (fun r =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨(n : ℕ), n.pos, hR0exponent r⟩)
  have hHker (r : R0) : H ≤ MonoidHom.ker (f r.1) := by
    intro g hg
    have hclosure : R0 ≤ MonoidHom.ker (t g) := by
      rw [Subgroup.closure_le]
      intro x hx
      change t g x = 1
      rw [hpair]
      exact (show g ∈ MonoidHom.ker (f x) from
        (iInf_le (fun r : S => MonoidHom.ker (f r.1)) ⟨x, hx⟩) hg)
    rw [MonoidHom.mem_ker, ← hpair]
    exact hclosure r.property
  let f0 : R0 →* (Q →* DiscreteNthRootsSubgroup L (n : ℕ)) :=
    { toFun := fun r => QuotientGroup.lift H (f r.1) (hHker r)
      map_one' := by
        apply MonoidHom.ext
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
        simp
      map_mul' := by
        intro r s
        apply MonoidHom.ext
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
        simp }
  have hf0 : Function.Injective f0 := by
    intro r s hrs
    apply Subtype.ext
    apply hf
    apply MonoidHom.ext
    intro g
    have hvalue := DFunLike.congr_fun hrs (QuotientGroup.mk' H g)
    exact hvalue
  let t0 : Q →* (R0 →* DiscreteNthRootsSubgroup L (n : ℕ)) :=
    { toFun := fun q =>
        { toFun := fun r => f0 r q
          map_one' := by simp
          map_mul' := by intro r s; exact DFunLike.congr_fun (map_mul f0 r s) q }
      map_one' := by
        apply MonoidHom.ext
        intro r
        exact map_one (f0 r)
      map_mul' := by
        intro q p
        apply MonoidHom.ext
        intro r
        exact map_mul (f0 r) q p }
  have ht0 : Function.Injective t0 := by
    intro q p hqp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective H p
    apply (QuotientGroup.eq_iff_div_mem).2
    dsimp only [H]
    rw [Subgroup.mem_iInf]
    intro r
    rw [MonoidHom.mem_ker, map_div]
    have hvalue := DFunLike.congr_fun hqp
      (⟨r.1, Subgroup.subset_closure r.2⟩ : R0)
    change f r.1 g = f r.1 h at hvalue
    rw [hvalue]
    exact div_self' _
  have hQexponent : ∀ q : Q, q ^ (n : ℕ) = 1 := by
    intro q
    apply ht0
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro r
    apply Subtype.ext
    exact (t0 q r).2
  obtain ⟨dualQ⟩ := finiteNthRootsCharacterDuality
    (G := Q) (K := K) (L := L) n hmu hQexponent
  obtain ⟨dualR0⟩ := finiteNthRootsCharacterDuality
    (G := R0) (K := K) (L := L) n hmu hR0exponent
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : Finite (DiscreteNthRootsSubgroup L (n : ℕ)) :=
    inferInstanceAs (Finite (nthRootsSubgroup L (n : ℕ)))
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype R0 := Fintype.ofFinite R0
  let : Finite (R0 →* DiscreteNthRootsSubgroup L (n : ℕ)) :=
    Finite.of_injective
      (fun psi : R0 →* DiscreteNthRootsSubgroup L (n : ℕ) =>
        (psi : R0 → DiscreteNthRootsSubgroup L (n : ℕ)))
      DFunLike.coe_injective
  let : Fintype (R0 →* DiscreteNthRootsSubgroup L (n : ℕ)) :=
    Fintype.ofFinite _
  have hcardR0Q : Fintype.card R0 ≤ Fintype.card Q :=
    Fintype.card_le_of_injective
      (fun r : R0 => dualQ (f0 r)) (dualQ.injective.comp hf0)
  have hcardQR0 : Fintype.card Q ≤ Fintype.card R0 :=
    Fintype.card_le_of_injective
      (fun q : Q => dualR0 (t0 q)) (dualR0.injective.comp ht0)
  have hcardQTarget :
      Fintype.card Q =
        Fintype.card (R0 →* DiscreteNthRootsSubgroup L (n : ℕ)) := by
    calc
      Fintype.card Q = Fintype.card R0 := Nat.le_antisymm hcardQR0 hcardR0Q
      _ = Fintype.card (R0 →* DiscreteNthRootsSubgroup L (n : ℕ)) :=
        Fintype.card_congr dualR0.symm.toEquiv
  have ht0surjective : Function.Surjective t0 :=
    ht0.surjective_of_finite (Fintype.equivOfCardEq hcardQTarget)
  obtain ⟨q, hq⟩ := ht0surjective (chi.comp R0.subtype)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  refine ⟨g, ?_⟩
  intro r hr
  have hvalue := DFunLike.congr_fun hq
    (⟨r, Subgroup.subset_closure hr⟩ : R0)
  change f r g = chi r at hvalue
  rw [hpair]
  exact hvalue

section RadicalExtensionPairing

variable [IsSepClosure K Omega]

def kummerRadicalExtensionRestrictedTranspose
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    Gal(kummerRadicalExtension
        (K := K) (Omega := Omega) n Delta.1/K) →*
      (RestrictedRadicalQuotient n Delta →*
        nthRootsSubgroup
          (kummerRadicalExtension
            (K := K) (Omega := Omega) n Delta.1) (n : ℕ)) := by
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  letI : IsGalois K E := kummerRadicalExtension_isGalois n Delta.1
  exact restrictedKummerTranspose n hmu Delta
    (le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1)

theorem kummerRadicalExtensionRestrictedTranspose_injective
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    Function.Injective
      (kummerRadicalExtensionRestrictedTranspose
        (K := K) (Omega := Omega) n hn hmu Delta) := by
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  let : IsGalois K E := kummerRadicalExtension_isGalois n Delta.1
  exact restrictedKummerTranspose_injective_of_adjoin n hmu Delta
    (le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1)
    (kummerRadicalExtension_internalRoots_adjoin_eq_top n Delta)

theorem restrictedKummerTranspose_evaluation_continuous
    {L : Type*} [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (q : RestrictedRadicalQuotient n Delta) :
    @Continuous (Gal(L/K)) (DiscreteNthRootsSubgroup L (n : ℕ))
      inferInstance
      (DiscreteNthRootsSubgroup.instTopologicalSpaceSubtypeUnitsMemSubgroup
        L (n : ℕ))
      (fun sigma => restrictedKummerTranspose n hmu Delta hDelta sigma q) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hbase : NthRootsOfUnityInBase (K := K) (L := L) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := L) n hmu
  obtain ⟨a, rfl⟩ :=
    restrictedRadicalQuotientMk_surjective n Delta q
  let aD : D.carrier := restrictedRadicalInclusion n Delta hDelta a
  have hcontinuous := infiniteKummerRootCharacter_continuous n hbase aD
  exact hcontinuous.congr (fun _ => rfl)

def restrictedKummerEvaluationLocus
    {L : Type*} [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (chi : RestrictedRadicalQuotient n Delta →*
      nthRootsSubgroup L (n : ℕ))
    (q : RestrictedRadicalQuotient n Delta) : Set Gal(L/K) :=
  {sigma | restrictedKummerTranspose n hmu Delta hDelta sigma q = chi q}

theorem restrictedKummerEvaluationLocus_isClosed
    {L : Type*} [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (chi : RestrictedRadicalQuotient n Delta →*
      nthRootsSubgroup L (n : ℕ))
    (q : RestrictedRadicalQuotient n Delta) :
    IsClosed (restrictedKummerEvaluationLocus n hmu Delta hDelta chi q) := by
  let : TopologicalSpace (nthRootsSubgroup L (n : ℕ)) :=
    DiscreteNthRootsSubgroup.instTopologicalSpaceSubtypeUnitsMemSubgroup
      L (n : ℕ)
  let : DiscreteTopology (nthRootsSubgroup L (n : ℕ)) :=
    DiscreteNthRootsSubgroup.instDiscreteTopologySubtypeUnitsMemSubgroup
      L (n : ℕ)
  let : T2Space (nthRootsSubgroup L (n : ℕ)) :=
    @DiscreteTopology.toT2Space (nthRootsSubgroup L (n : ℕ))
      (DiscreteNthRootsSubgroup.instTopologicalSpaceSubtypeUnitsMemSubgroup L (n : ℕ))
      (DiscreteNthRootsSubgroup.instDiscreteTopologySubtypeUnitsMemSubgroup L (n : ℕ))
  exact isClosed_eq
    (restrictedKummerTranspose_evaluation_continuous n hmu Delta hDelta q)
    continuous_const

theorem restrictedKummerEvaluationLocus_isCompact
    {L : Type*} [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (chi : RestrictedRadicalQuotient n Delta →*
      nthRootsSubgroup L (n : ℕ))
    (q : RestrictedRadicalQuotient n Delta) :
    IsCompact (restrictedKummerEvaluationLocus n hmu Delta hDelta chi q) :=
  (restrictedKummerEvaluationLocus_isClosed
    n hmu Delta hDelta chi q).isCompact

theorem mem_iInter_restrictedKummerEvaluationLocus_iff
    {L : Type*} [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (chi : RestrictedRadicalQuotient n Delta →*
      nthRootsSubgroup L (n : ℕ))
    (sigma : Gal(L/K)) :
    sigma ∈ ⋂ q, restrictedKummerEvaluationLocus
        n hmu Delta hDelta chi q ↔
      restrictedKummerTranspose n hmu Delta hDelta sigma = chi := by
  rw [Set.mem_iInter]
  constructor
  · intro h
    apply MonoidHom.ext
    exact h
  · intro h q
    exact DFunLike.congr_fun h q

theorem exists_kummerRadicalExtensionRestrictedTranspose_match_finset
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (S : Finset (RestrictedRadicalQuotient n Delta))
    (chi : RestrictedRadicalQuotient n Delta →*
      nthRootsSubgroup
        (kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1) (n : ℕ)) :
    ∃ sigma : Gal(kummerRadicalExtension
        (K := K) (Omega := Omega) n Delta.1/K),
      ∀ q ∈ S,
        kummerRadicalExtensionRestrictedTranspose
          n hn hmu Delta sigma q = chi q := by
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  let : IsGalois K E := kummerRadicalExtension_isGalois n Delta.1
  let : IsMulCommutative Gal(E/K) :=
    kummerRadicalExtension_isMulCommutative n hmu Delta.1
  let : CommGroup Gal(E/K) := by infer_instance
  let hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := E) n :=
    le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1
  let f : RestrictedRadicalQuotient n Delta →*
      (Gal(E/K) →* DiscreteNthRootsSubgroup E (n : ℕ)) :=
    restrictedQuotientKummerCharacter n hmu Delta hDelta
  let t : Gal(E/K) →*
      (RestrictedRadicalQuotient n Delta →*
        DiscreteNthRootsSubgroup E (n : ℕ)) :=
    restrictedKummerTranspose n hmu Delta hDelta
  apply exists_pairing_element_matching_finset
    (K := K) n hmu
    (restrictedRadicalQuotient_pow_eq_one n Delta)
    f t (fun _ _ => rfl)
    (restrictedQuotientKummerCharacter_injective n hmu Delta hDelta)
    _ S chi
  intro q
  exact restrictedKummerTranspose_evaluation_continuous
    n hmu Delta hDelta q

theorem kummerRadicalExtensionRestrictedTranspose_surjective
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    Function.Surjective
      (kummerRadicalExtensionRestrictedTranspose
        (K := K) (Omega := Omega) n hn hmu Delta) := by
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  let : IsGalois K E := kummerRadicalExtension_isGalois n Delta.1
  let hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := E) n :=
    le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1
  intro chi
  have hintersection :
      (⋂ q, restrictedKummerEvaluationLocus
        n hmu Delta hDelta chi q).Nonempty := by
    apply CompactSpace.iInter_nonempty
    · intro q
      exact restrictedKummerEvaluationLocus_isClosed
        n hmu Delta hDelta chi q
    · intro S
      obtain ⟨sigma, hsigma⟩ :=
        exists_kummerRadicalExtensionRestrictedTranspose_match_finset
          (K := K) (Omega := Omega) n hn hmu Delta S chi
      refine ⟨sigma, ?_⟩
      rw [Set.mem_iInter₂]
      intro q hq
      exact hsigma q hq
  obtain ⟨sigma, hsigma⟩ := hintersection
  refine ⟨sigma, ?_⟩
  exact (mem_iInter_restrictedKummerEvaluationLocus_iff
    n hmu Delta hDelta chi sigma).1 hsigma

def kummerRadicalExtensionRestrictedTransposeMulEquiv
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    Gal(kummerRadicalExtension
        (K := K) (Omega := Omega) n Delta.1/K) ≃*
      (RestrictedRadicalQuotient n Delta →*
        nthRootsSubgroup
          (kummerRadicalExtension
            (K := K) (Omega := Omega) n Delta.1) (n : ℕ)) :=
  MulEquiv.ofBijective
    (kummerRadicalExtensionRestrictedTranspose n hn hmu Delta)
    ⟨kummerRadicalExtensionRestrictedTranspose_injective n hn hmu Delta,
      kummerRadicalExtensionRestrictedTranspose_surjective n hn hmu Delta⟩

end RadicalExtensionPairing

end KummerTheory
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitPowerQuotient
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

def totalPlaceCard
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  Fintype.card (InfinitePlace K) + S.card

theorem totalPlaceCard_eq_sUnitLogRank_add_one
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    totalPlaceCard (K := K) S =
      SUnitGroup.logRank (K := K) S + 1 := by
  unfold totalPlaceCard SUnitGroup.logRank
  have hinfinite :
      0 < Fintype.card (InfinitePlace K) :=
    Fintype.card_pos
  omega

noncomputable def multiplicativeZModProductEquivPiSucc
    (n r : ℕ) :
    Multiplicative (ZMod n) ×
        Multiplicative (Fin r → ZMod n) ≃*
      (Fin (r + 1) → Multiplicative (ZMod n)) where
  toFun x i :=
    Fin.cases x.1
      (fun j => Multiplicative.ofAdd (x.2.toAdd j)) i
  invFun f :=
    (f 0,
      Multiplicative.ofAdd
        (fun j => (f j.succ).toAdd))
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · apply Multiplicative.toAdd.injective
      funext j
      rfl
  right_inv := by
    intro f
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  map_mul' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

def finsuppModHom (d n : ℕ) :
    (Fin d →₀ ℤ) →+ (Fin d → ZMod n) where
  toFun x i := x i
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

theorem finsuppModHom_surjective (d n : ℕ) :
    Function.Surjective (finsuppModHom d n) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  let x' : Fin d →₀ ℤ :=
    (Finsupp.equivFunOnFinite).symm x
  refine ⟨x', ?_⟩
  ext i
  exact hx i

theorem finsuppModHom_ker (d n : ℕ) :
    (finsuppModHom d n).ker =
      LocalFieldTheory.nsmulAddSubgroup (Fin d →₀ ℤ) n := by
  ext x
  constructor
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
    let y : Fin d → ℤ := fun i => (x i) / n
    let y' : Fin d →₀ ℤ :=
      (Finsupp.equivFunOnFinite).symm y
    refine ⟨y', ?_⟩
    ext i
    have hdiv : (n : ℤ) ∣ x i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hx i
    change (n : ℤ) * (x i / n) = x i
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdiv
  · intro hx
    rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [AddMonoidHom.mem_ker]
    ext i
    simp [finsuppModHom]

noncomputable def finsuppNsmulQuotientEquivPiZMod
    (d n : ℕ) :
    (Fin d →₀ ℤ) ⧸
        LocalFieldTheory.nsmulAddSubgroup (Fin d →₀ ℤ) n ≃+
      (Fin d → ZMod n) := by
  rw [← finsuppModHom_ker d n]
  exact QuotientAddGroup.quotientKerEquivOfSurjective
    (finsuppModHom d n)
    (finsuppModHom_surjective d n)

noncomputable def multiplicativeFinsuppNthPowerQuotientEquivPiZMod
    (d n : ℕ) :
    Multiplicative (Fin d →₀ ℤ) ⧸
        (powMonoidHom n :
          Multiplicative (Fin d →₀ ℤ) →*
            Multiplicative (Fin d →₀ ℤ)).range ≃*
      Multiplicative (Fin d → ZMod n) := by
  rw [
    LocalFieldTheory.powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  exact (finsuppNsmulQuotientEquivPiZMod d n).toMultiplicative

noncomputable instance finite_finsupp_nsmulQuotient
    (d : ℕ) (n : ℕ+) :
    Finite
      ((Fin d →₀ ℤ) ⧸
        LocalFieldTheory.nsmulAddSubgroup
          (Fin d →₀ ℤ) (n : ℕ)) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact Finite.of_equiv
    (Fin d → ZMod (n : ℕ))
    (finsuppNsmulQuotientEquivPiZMod d n).symm

theorem card_finsupp_nsmulQuotient
    (d : ℕ) (n : ℕ+) :
    Nat.card
        ((Fin d →₀ ℤ) ⧸
          LocalFieldTheory.nsmulAddSubgroup
            (Fin d →₀ ℤ) (n : ℕ)) =
      (n : ℕ) ^ d := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  rw [Nat.card_congr
    (finsuppNsmulQuotientEquivPiZMod d n).toEquiv,
    Nat.card_pi]
  simp

omit [NumberField K] in

theorem n_dvd_numberField_torsionOrder
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (n : ℕ) ∣ NumberField.Units.torsionOrder K := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := hmu
  have hζprim : IsPrimitiveRoot ζ (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hζ
  let ζO : 𝓞 K := hζprim.toInteger
  have hζOprim : IsPrimitiveRoot ζO (n : ℕ) :=
    hζprim.toInteger_isPrimitiveRoot
  let hu : IsUnit ζO := hζOprim.isUnit n.ne_zero
  let u : (𝓞 K)ˣ := hu.unit
  have huval : (u : 𝓞 K) = ζO :=
    hu.unit_spec
  have huprim : IsPrimitiveRoot u (n : ℕ) := by
    rw [← IsPrimitiveRoot.coe_units_iff, huval]
    exact hζOprim
  have hutorsion : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion,
      CommGroup.mem_torsion,
      isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, n.pos, huprim.pow_eq_one⟩
  let ut : NumberField.Units.torsion K :=
    ⟨u, hutorsion⟩
  have hutprim : IsPrimitiveRoot ut (n : ℕ) := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact huprim
  rw [NumberField.Units.torsionOrder,
    hutprim.eq_orderOf]
  exact orderOf_dvd_natCard ut

include numberFieldK in

theorem card_numberField_torsion_nthPowerQuotient
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (NumberField.Units.torsion K ⧸
          (powMonoidHom (n : ℕ) :
            NumberField.Units.torsion K →*
              NumberField.Units.torsion K).range) =
      (n : ℕ) := by
  let T := NumberField.Units.torsion K
  let P :=
    (powMonoidHom (n : ℕ) : T →* T).range
  have hcardP :
      Nat.card P =
        Nat.card T / (Nat.card T).gcd (n : ℕ) := by
    exact IsCyclic.card_powMonoidHom_range T (n : ℕ)
  have hgcd_dvd : (Nat.card T).gcd (n : ℕ) ∣ Nat.card T :=
    Nat.gcd_dvd_left _ _
  have hcard_factor :
      (Nat.card T).gcd (n : ℕ) *
          (Nat.card T / (Nat.card T).gcd (n : ℕ)) =
        Nat.card T :=
    Nat.mul_div_cancel' hgcd_dvd
  have hquotient :
      Nat.card (T ⧸ P) *
          (Nat.card T / (Nat.card T).gcd (n : ℕ)) =
        Nat.card T := by
    rw [← hcardP]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup P).symm
  have hfactor_pos :
      0 < Nat.card T / (Nat.card T).gcd (n : ℕ) := by
    rw [Nat.div_pos_iff]
    have hTpos : 0 < Nat.card T := Nat.card_pos
    exact ⟨Nat.gcd_pos_of_pos_left _ hTpos,
      Nat.gcd_le_left (m := Nat.card T) (n : ℕ) hTpos⟩
  have hcard :
      Nat.card (T ⧸ P) =
        (Nat.card T).gcd (n : ℕ) := by
    exact Nat.eq_of_mul_eq_mul_right hfactor_pos
      (hquotient.trans hcard_factor.symm)
  change Nat.card (T ⧸ P) = (n : ℕ)
  rw [hcard, Nat.gcd_eq_right]
  simpa [T, NumberField.Units.torsionOrder] using
    n_dvd_numberField_torsionOrder (K := K) n hmu

noncomputable def numberFieldTorsionNthPowerQuotientEquivZMod
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    NumberField.Units.torsion K ⧸
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range ≃*
      Multiplicative (ZMod (n : ℕ)) := by
  letI : IsCyclic
      (NumberField.Units.torsion K ⧸
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range) :=
    isCyclic_of_surjective
      (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range)
      (QuotientGroup.mk'_surjective _)
  apply mulEquivOfCyclicCardEq
  rw [card_numberField_torsion_nthPowerQuotient
    (K := K) n hmu]
  simp

noncomputable instance finite_sUnit_nthPowerQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ+) :
    Finite
      (SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range) := by
  apply LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
    (SUnitGroup (K := K) S)
    (NumberField.Units.torsion K ×
      Multiplicative
        (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
    (n : ℕ)
    (SUnitGroup.decomposition (K := K) S)

theorem card_sUnit_nthPowerQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (SUnitGroup (K := K) S ⧸
          (powMonoidHom (n : ℕ) :
            SUnitGroup (K := K) S →*
              SUnitGroup (K := K) S).range) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  let F :=
    Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hfree :
      Nat.card
          (Multiplicative F ⧸
            (powMonoidHom (n : ℕ) :
              Multiplicative F →* Multiplicative F).range) =
        (n : ℕ) ^ SUnitGroup.logRank (K := K) S := by
    have htransport :=
      LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
        F (n : ℕ)
    rw [htransport]
    exact card_finsupp_nsmulQuotient
      (SUnitGroup.logRank (K := K) S) n
  have hplace :
      totalPlaceCard (K := K) S =
        SUnitGroup.logRank (K := K) S + 1 := by
    unfold totalPlaceCard SUnitGroup.logRank
    have hinfinite :
        0 < Fintype.card (InfinitePlace K) :=
      Fintype.card_pos
    omega
  calc
    Nat.card
        (SUnitGroup (K := K) S ⧸
          (powMonoidHom (n : ℕ) :
            SUnitGroup (K := K) S →*
              SUnitGroup (K := K) S).range) =
        Nat.card
          ((NumberField.Units.torsion K × Multiplicative F) ⧸
            (powMonoidHom (n : ℕ) :
              NumberField.Units.torsion K × Multiplicative F →*
                NumberField.Units.torsion K ×
                  Multiplicative F).range) := by
      exact Nat.card_congr
        (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
          (SUnitGroup (K := K) S)
          (NumberField.Units.torsion K × Multiplicative F)
          (n : ℕ)
          (SUnitGroup.decomposition (K := K) S)).toEquiv
    _ =
        Nat.card
          ((NumberField.Units.torsion K ⧸
              (powMonoidHom (n : ℕ) :
                NumberField.Units.torsion K →*
                  NumberField.Units.torsion K).range) ×
            (Multiplicative F ⧸
              (powMonoidHom (n : ℕ) :
                Multiplicative F →* Multiplicative F).range)) := by
      exact Nat.card_congr
        (LocalFieldTheory.nthPowerProductQuotientEquiv
          (NumberField.Units.torsion K) (Multiplicative F)
          (n : ℕ)).toEquiv
    _ =
        (n : ℕ) *
          (n : ℕ) ^ SUnitGroup.logRank (K := K) S := by
      rw [Nat.card_prod,
        card_numberField_torsion_nthPowerQuotient (K := K) n hmu,
        hfree]
    _ = (n : ℕ) ^ totalPlaceCard (K := K) S := by
      rw [hplace, pow_succ']

noncomputable def sUnitNthPowerQuotientCoordinates
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range ≃*
      Multiplicative (ZMod (n : ℕ)) ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
  (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
      (SUnitGroup (K := K) S)
      (NumberField.Units.torsion K ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
      (n : ℕ)
      (SUnitGroup.decomposition (K := K) S)).trans <|
    (LocalFieldTheory.nthPowerProductQuotientEquiv
      (NumberField.Units.torsion K)
      (Multiplicative
        (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
      (n : ℕ)).trans <|
      MulEquiv.prodCongr
        (numberFieldTorsionNthPowerQuotientEquivZMod
          (K := K) n hmu)
        (multiplicativeFinsuppNthPowerQuotientEquivPiZMod
          (SUnitGroup.logRank (K := K) S) (n : ℕ))

theorem mem_sUnitGroup_of_pow_mem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+) (x : Kˣ)
    (hx : x ^ (n : ℕ) ∈ SUnitGroup (K := K) S) :
    x ∈ SUnitGroup (K := K) S := by
  rw [mem_SUnitGroup_iff] at hx ⊢
  intro v hv
  have hpow := hx v hv
  change
    v.valuation K (((x : Kˣ) : K) ^ (n : ℕ)) = 1
      at hpow
  rw [map_pow] at hpow
  exact
    (pow_eq_one_iff_left
      (a := v.valuation K ((x : Kˣ) : K)) n.ne_zero).mp hpow

def fullSUnitKummerSubgroup
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.KummerSubgroup K n :=
  ⟨SUnitGroup (K := K) S ⊔
      KummerTheory.unitNthPowersSubgroup K n,
    le_sup_right⟩

def sUnitToFullSUnitKummerSubgroup
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      (fullSUnitKummerSubgroup (K := K) n S).1 :=
  Subgroup.inclusion le_sup_left

def sUnitToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  (KummerTheory.restrictedRadicalQuotientMk
      n (fullSUnitKummerSubgroup (K := K) n S)).comp
    (sUnitToFullSUnitKummerSubgroup (K := K) n S)

theorem nthPowerSubgroup_le_ker_sUnitToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range ≤
      MonoidHom.ker
        (sUnitToFullSUnitRadicalQuotient (K := K) n S) := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) S)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [MonoidHom.mem_ker, map_pow]
  apply
    (KummerTheory.restrictedRadicalQuotientMk_eq_one_iff
      n (fullSUnitKummerSubgroup (K := K) n S) _).2
  exact
    (KummerTheory.mem_restrictedNthPowersSubgroup_iff
      n (fullSUnitKummerSubgroup (K := K) n S)).2
      ⟨(y : Kˣ), rfl⟩

def sUnitNthPowerQuotientToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range →*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  QuotientGroup.lift
    (powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range
    (sUnitToFullSUnitRadicalQuotient (K := K) n S)
    (nthPowerSubgroup_le_ker_sUnitToFullSUnitRadicalQuotient
      (K := K) n S)

theorem sUnitNthPowerQuotientToFullSUnitRadicalQuotient_surjective
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
        (K := K) n S) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    KummerTheory.restrictedRadicalQuotientMk_surjective
      n (fullSUnitKummerSubgroup (K := K) n S) q
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Subgroup.mem_sup.1 x.property
  let yS : SUnitGroup (K := K) S := ⟨y, hy⟩
  refine
    ⟨QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range yS, ?_⟩
  change
    KummerTheory.restrictedRadicalQuotientMk
        n (fullSUnitKummerSubgroup (K := K) n S)
        (sUnitToFullSUnitKummerSubgroup (K := K) n S yS) =
      KummerTheory.restrictedRadicalQuotientMk
        n (fullSUnitKummerSubgroup (K := K) n S) x
  apply
    (KummerTheory.restrictedRadicalQuotientMk_eq_iff
      n (fullSUnitKummerSubgroup (K := K) n S) _ _).2
  change y / x.1 ∈ KummerTheory.unitNthPowersSubgroup K n
  rw [← hyz]
  simpa using
    (KummerTheory.unitNthPowersSubgroup K n).inv_mem hz

theorem sUnitNthPowerQuotientToFullSUnitRadicalQuotient_injective
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
        (K := K) n S) := by
  intro q r hqr
  induction q using QuotientGroup.induction_on' with
  | _ x =>
      induction r using QuotientGroup.induction_on' with
      | _ y =>
          apply (QuotientGroup.eq_iff_div_mem).2
          have hglobal :
              ((x : Kˣ) / (y : Kˣ)) ∈
                KummerTheory.unitNthPowersSubgroup K n := by
            have hrestricted :=
              (KummerTheory.restrictedRadicalQuotientMk_eq_iff
                n (fullSUnitKummerSubgroup (K := K) n S) _ _).1 hqr
            exact
              (KummerTheory.mem_restrictedNthPowersSubgroup_iff
                n (fullSUnitKummerSubgroup (K := K) n S)).1 hrestricted
          obtain ⟨z, hz⟩ :=
            (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hglobal
          have hzpow :
              z ^ (n : ℕ) ∈ SUnitGroup (K := K) S := by
            rw [hz]
            exact (SUnitGroup (K := K) S).div_mem x.property y.property
          let zS : SUnitGroup (K := K) S :=
            ⟨z, mem_sUnitGroup_of_pow_mem (K := K) S n z hzpow⟩
          apply
            (MonoidHom.mem_range
              (G := SUnitGroup (K := K) S)).2
          refine ⟨zS, ?_⟩
          rw [powMonoidHom_apply]
          apply Subtype.ext
          exact hz

noncomputable def sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range ≃*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  MulEquiv.ofBijective
    (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
      (K := K) n S)
    ⟨sUnitNthPowerQuotientToFullSUnitRadicalQuotient_injective
        (K := K) n S,
      sUnitNthPowerQuotientToFullSUnitRadicalQuotient_surjective
        (K := K) n S⟩

noncomputable instance finite_fullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      (KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S)) :=
  Finite.of_equiv
    (SUnitGroup (K := K) S ⧸
      (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range)
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S)

theorem card_fullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (KummerTheory.RestrictedRadicalQuotient
          n (fullSUnitKummerSubgroup (K := K) n S)) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  rw [← card_sUnit_nthPowerQuotient (K := K) S n hmu]
  exact Nat.card_congr
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S).symm.toEquiv

end KummerTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitCore
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CyclicCohomology

universe u

noncomputable instance rationalSeparableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) :=
    AlgebraicClosure.instAlgebra ℚ
  IntermediateField.algebra' (R' := ℚ)
    (separableClosure ℚ (AlgebraicClosure ℚ))

noncomputable instance rationalIntermediateFieldAlgebra
    (E : IntermediateField ℚ (SeparableClosure ℚ)) :
    Algebra ℚ E :=
  IntermediateField.algebra' (R' := ℚ) E

noncomputable instance rationalIntermediateFieldNumberField
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E] :
    NumberField E :=
  NumberField.of_module_finite ℚ E

noncomputable instance rationalClosedSubgroupQuotientFintype
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Fintype (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
  Fintype.ofFinite _

theorem rationalRelativeIdeleClassEmbedding_classInclusion
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F]
    (h : E ≤ F)
    (c : IdeleClassGroup ℚ) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h)
        (RelativeIdeleGroup.classInclusion ℚ E c) =
      RelativeIdeleGroup.classInclusion ℚ F c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  rfl

noncomputable abbrev rationalAbsoluteGaloisIdeleClassAction
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ E) := by
  letI :
      MulDistribMulAction (E ≃ₐ[ℚ] E)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ E
  exact
    MulDistribMulAction.compHom
      (RelativeIdeleGroup.ClassGroup ℚ E)
      (AlgEquiv.restrictNormalHom E)

noncomputable instance rationalFiniteGaloisIdeleClassMulDistribMulAction
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ E) :=
  rationalAbsoluteGaloisIdeleClassAction E

private instance
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    Monoid (RelativeIdeleGroup.ClassGroup ℚ E) :=
  inferInstance

noncomputable instance :
    ∀ E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ),
      MulDistribMulAction
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
  fun E => rationalAbsoluteGaloisIdeleClassAction E

private noncomputable instance :
    ∀ E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ),
      SMul
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
  fun E => (rationalAbsoluteGaloisIdeleClassAction E).toSMul

@[simp]
theorem rationalAbsoluteGaloisIdeleClass_smul_mk
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (a : RelativeIdeleGroup ℚ E) :
    σ • QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup ℚ E) a =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ E)
        ((AlgEquiv.restrictNormalHom E σ) • a) :=
  rfl

theorem rationalRelativeAdeleEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h)
        (RelativeIdeleGroup.conjugation ℚ E τ z) =
      RelativeIdeleGroup.conjugation ℚ F
        (AlgEquiv.restrictNormalHom F σ)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.conjugation_tmul,
        RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
      apply Subtype.ext
      calc
        ((IntermediateField.inclusion h (τ x) : F) :
            SeparableClosure ℚ) =
            ((τ x : E) : SeparableClosure ℚ) := rfl
        _ = σ (x : SeparableClosure ℚ) := hστ x
        _ = σ ((IntermediateField.inclusion h x : F) :
            SeparableClosure ℚ) := rfl
        _ = (((AlgEquiv.restrictNormalHom F σ)
              (IntermediateField.inclusion h x) : F) :
            SeparableClosure ℚ) :=
          (AlgEquiv.restrictNormal_commutes σ F
            (IntermediateField.inclusion h x)).symm
  | add x y hx hy =>
      simp only [map_add, hx, hy]

theorem rationalRelativeIdeleEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (a : RelativeIdeleGroup ℚ E) :
    RelativeIdeleGroup.ideleEmbedding (IntermediateField.inclusion h)
        (τ • a) =
      (AlgEquiv.restrictNormalHom F σ) •
        RelativeIdeleGroup.ideleEmbedding (IntermediateField.inclusion h) a := by
  apply Units.ext
  exact
    rationalRelativeAdeleEmbedding_conjugation_of_restrict
      h σ τ hστ
      (a : RelativeAdeleRing ℚ E)

theorem
    rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) (τ • c) =
      σ • RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ F))
    (rationalRelativeIdeleEmbedding_conjugation_of_restrict
      h σ τ hστ a)

theorem rationalRelativeIdeleClassEmbedding_smul
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) (σ • c) =
      σ • RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c := by
  apply rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
    h σ (AlgEquiv.restrictNormalHom E σ)
  intro x
  simp only [AlgEquiv.restrictNormalHom_apply]

theorem
    rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    (AlgEquiv.restrictNormalHom F σ) •
        RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c =
      RelativeIdeleGroup.classEmbedding
        ((AlgEquiv.restrictNormalHom F σ).toAlgHom.comp
          (IntermediateField.inclusion h)) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ F))
  apply Units.ext
  change
    RelativeIdeleGroup.conjugation ℚ F
        (AlgEquiv.restrictNormalHom F σ)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h)
          (a : RelativeAdeleRing ℚ E)) =
      RelativeIdeleGroup.adeleEmbedding
        ((AlgEquiv.restrictNormalHom F σ).toAlgHom.comp
          (IntermediateField.inclusion h))
        (a : RelativeAdeleRing ℚ E)
  induction (a : RelativeAdeleRing ℚ E) using
      TensorProduct.inductionOn with
  | tmul y x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        RelativeIdeleGroup.conjugation_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

noncomputable def rationalRelativeIdeleClassTransition
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F) :
    MulDistribMulActionHom
      (MonoidHom.id
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (RelativeIdeleGroup.ClassGroup ℚ E)
      (RelativeIdeleGroup.ClassGroup ℚ F) where
  toMonoidHom :=
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h)
  map_smul' σ c := by
    simpa using rationalRelativeIdeleClassEmbedding_smul h σ c

theorem rationalRelativeAdeleEmbedding_self
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [NumberField E]
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding
      (IntermediateField.inclusion (show E ≤ E from le_rfl)) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

theorem rationalRelativeAdeleEmbedding_comp
    {E F H : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F] [NumberField H]
    (hEF : E ≤ F) (hFH : F ≤ H)
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion hFH)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion hEF) z) =
      RelativeIdeleGroup.adeleEmbedding
        (IntermediateField.inclusion (hEF.trans hFH)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

theorem rationalRelativeIdeleClassEmbedding_self
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [NumberField E]
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding
      (IntermediateField.inclusion (show E ≤ E from le_rfl)) c = c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ E))
    (Units.ext
      (rationalRelativeAdeleEmbedding_self E
        (a : RelativeAdeleRing ℚ E)))

theorem rationalRelativeIdeleClassEmbedding_comp
    {E F H : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F] [NumberField H]
    (hEF : E ≤ F) (hFH : F ≤ H)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hFH)
        (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hEF) c) =
      RelativeIdeleGroup.classEmbedding
        (IntermediateField.inclusion (hEF.trans hFH)) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ H))
    (Units.ext
      (rationalRelativeAdeleEmbedding_comp hEF hFH
        (a : RelativeAdeleRing ℚ E)))

noncomputable instance :
    DirectedSystem
      (fun E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
        RelativeIdeleGroup.ClassGroup ℚ E)
      (fun _ _ h => rationalRelativeIdeleClassTransition h) where
  map_self {i} c :=
    rationalRelativeIdeleClassEmbedding_self
      (i : IntermediateField ℚ (SeparableClosure ℚ)) c
  map_map {k} {j} {i} hIJ hJK c :=
    rationalRelativeIdeleClassEmbedding_comp
      (E := (i : IntermediateField ℚ (SeparableClosure ℚ)))
      (F := (j : IntermediateField ℚ (SeparableClosure ℚ)))
      (H := (k : IntermediateField ℚ (SeparableClosure ℚ)))
      hIJ hJK c

noncomputable abbrev rationalIdeleClassDirectLimit :=
  DirectLimit
    (fun E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
      RelativeIdeleGroup.ClassGroup ℚ E)
    (fun _ _ h => rationalRelativeIdeleClassTransition h)

noncomputable instance rationalIdeleClassDirectLimitMonoid :
    Monoid rationalIdeleClassDirectLimit :=
  DirectLimit.instMonoid

theorem rationalIdeleClassDirectLimit_mk_apply
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (c : RelativeIdeleGroup.ClassGroup ℚ E)
    (h : E ≤ F) :
    (⟦⟨F, RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c⟩⟧ :
        rationalIdeleClassDirectLimit) =
      ⟦⟨E, c⟩⟧ := by
  exact
    DirectLimit.mk_apply
      (F := fun E :
        FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
          RelativeIdeleGroup.ClassGroup ℚ E)
      (f := fun _ _ h =>
        rationalRelativeIdeleClassTransition h)
      E F c h

def rationalRelativeIdeleClassToDirectLimit
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    RelativeIdeleGroup.ClassGroup ℚ E →*
      rationalIdeleClassDirectLimit where
  toFun c := ⟦⟨E, c⟩⟧
  map_one' := by
    exact
      (DirectLimit.one_def
        (G := fun E :
          FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
            RelativeIdeleGroup.ClassGroup ℚ E)
        (f := fun _ _ h =>
          rationalRelativeIdeleClassTransition h)
        E).symm
  map_mul' c d := by
    exact
      (DirectLimit.mul_def
        (G := fun E :
          FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
            RelativeIdeleGroup.ClassGroup ℚ E)
        (f := fun _ _ h =>
          rationalRelativeIdeleClassTransition h)
        E c d).symm

noncomputable instance
    rationalIdeleClassDirectLimitMulDistribMulAction :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      rationalIdeleClassDirectLimit :=
  DirectLimit.instMulDistribMulActionOfMulActionHomClass

noncomputable instance rationalIdeleClassDirectLimitSMul :
    SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      rationalIdeleClassDirectLimit :=
  rationalIdeleClassDirectLimitMulDistribMulAction.toSMul

noncomputable def rationalIdeleClassRepresentation :
    Rep ℤ (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  Rep.ofMulDistribMulAction
    (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    rationalIdeleClassDirectLimit

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitLocalPowerKernel
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

noncomputable def sUnitLocalPowerMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      ∀ v : T,
        ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range :=
  (IdeleGroup.principalLocalQuotientMap
      (K := K) T
      (fun v =>
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletion K)ˣ →*
            (v.1.adicCompletion K)ˣ).range)).comp
    (SUnitGroup (K := K) S).subtype

def sUnitLocalPowerKernel
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SUnitGroup (K := K) S) :=
  MonoidHom.ker (sUnitLocalPowerMap (K := K) n S T)

theorem mem_sUnitLocalPowerKernel_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : SUnitGroup (K := K) S) :
    x ∈ sUnitLocalPowerKernel (K := K) n S T ↔
      ∀ v : T,
        Units.map
            (algebraMap K
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)).toMonoidHom
            (x : Kˣ) ∈
          (powMonoidHom (n : ℕ) :
            ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range := by
  rw [sUnitLocalPowerKernel, MonoidHom.mem_ker]
  constructor
  · intro hx v
    have hv := congrFun hx v
    rw [Pi.one_apply] at hv
    exact (QuotientGroup.eq_one_iff _).mp hv
  · intro hx
    funext v
    exact (QuotientGroup.eq_one_iff _).mpr (hx v)

theorem nthPowerSubgroup_le_sUnitLocalPowerKernel
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range ≤
      sUnitLocalPowerKernel (K := K) n S T := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) S)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [sUnitLocalPowerKernel, MonoidHom.mem_ker, map_pow]
  change (sUnitLocalPowerMap (K := K) n S T y) ^ (n : ℕ) = 1
  funext v
  exact (QuotientGroup.eq_one_iff _).mpr
    ((MonoidHom.mem_range
      (G :=
        ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ)).mpr
      ⟨_, by rw [powMonoidHom_apply]⟩)

def sUnitLocalPowerKernelNthPowers
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sUnitLocalPowerKernel (K := K) n S T) :=
  ((powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range).comap
    (sUnitLocalPowerKernel (K := K) n S T).subtype

def sUnitLocalPowerKernelQuotientMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitLocalPowerKernel (K := K) n S T ⧸
        sUnitLocalPowerKernelNthPowers (K := K) n S T →*
      SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range :=
  QuotientGroup.map
    (sUnitLocalPowerKernelNthPowers (K := K) n S T)
    (powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range
    (sUnitLocalPowerKernel (K := K) n S T).subtype
    (by
      intro x hx
      exact hx)

theorem sUnitLocalPowerKernelQuotientMap_injective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitLocalPowerKernelQuotientMap (K := K) n S T) := by
  intro q r hqr
  induction q using QuotientGroup.induction_on' with
  | _ x =>
      induction r using QuotientGroup.induction_on' with
      | _ y =>
          apply (QuotientGroup.eq_iff_div_mem).2
          change
            (x.1 / y.1) ∈
              (powMonoidHom (n : ℕ) :
                SUnitGroup (K := K) S →*
                  SUnitGroup (K := K) S).range
          apply (QuotientGroup.eq_iff_div_mem).1
          exact hqr

noncomputable instance finite_sUnitLocalPowerKernelQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      (sUnitLocalPowerKernel (K := K) n S T ⧸
        sUnitLocalPowerKernelNthPowers (K := K) n S T) :=
  Finite.of_injective
    (sUnitLocalPowerKernelQuotientMap (K := K) n S T)
    (sUnitLocalPowerKernelQuotientMap_injective
      (K := K) n S T)

theorem card_sUnitLocalPowerKernelQuotient_le
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (sUnitLocalPowerKernel (K := K) n S T ⧸
          sUnitLocalPowerKernelNthPowers (K := K) n S T) ≤
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  rw [← card_sUnit_nthPowerQuotient (K := K) S n hmu]
  exact Nat.card_le_card_of_injective
    (sUnitLocalPowerKernelQuotientMap (K := K) n S T)
    (sUnitLocalPowerKernelQuotientMap_injective
      (K := K) n S T)

def sUnitLocalPowerRadical
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  (sUnitLocalPowerKernel (K := K) n S T).map
    (SUnitGroup (K := K) S).subtype

theorem mem_sUnitLocalPowerRadical_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitLocalPowerRadical (K := K) n S T ↔
      ∃ hx : x ∈ SUnitGroup (K := K) S,
        (⟨x, hx⟩ : SUnitGroup (K := K) S) ∈
          sUnitLocalPowerKernel (K := K) n S T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hlocal⟩
    exact ⟨⟨x, hx⟩, hlocal, rfl⟩

end KummerTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction
section
open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [hKLfinite : FiniteDimensional K L] [IsAbelianGalois K L]

theorem finitePlaceArtinCompletionIsUltrametricDist
    {F : Type} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ)) :
    IsUltrametricDist vF.Completion :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
      vF hvF)

noncomputable abbrev finitePlaceArtinCompletionValued
    {F : Type} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ)) :
    Valued vF.Completion ℝ≥0 :=
  letI : IsUltrametricDist vF.Completion :=
    finitePlaceArtinCompletionIsUltrametricDist vF hvF
  NormedField.toValued

noncomputable abbrev finitePlaceArtinCompletionValuativeRel
    {F : Type} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ)) :
    ValuativeRel vF.Completion := by
  letI : Valued vF.Completion ℝ≥0 :=
    finitePlaceArtinCompletionValued vF hvF
  exact ValuativeRel.ofValuation
    (Valued.v : Valuation vF.Completion ℝ≥0)

theorem
    finitePlaceArtinCompletionIsNonarchimedeanLocalField
    {F : Type} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ))
    [IsUltrametricDist vF.Completion]
    [NontriviallyNormedField vF.Completion]
    [(NormedField.valuation
      (K := vF.Completion)).IsNontrivial]
    [LocallyCompactSpace vF.Completion] :
    letI : Valued vF.Completion ℝ≥0 :=
      finitePlaceArtinCompletionValued vF hvF
    letI : ValuativeRel vF.Completion :=
      finitePlaceArtinCompletionValuativeRel vF hvF
    IsNonarchimedeanLocalField vF.Completion := by
  let : Valued vF.Completion ℝ≥0 :=
    finitePlaceArtinCompletionValued vF hvF
  let vC : Valuation vF.Completion ℝ≥0 := Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vF.Completion)).IsNontrivial)
  let : ValuativeRel vF.Completion :=
    finitePlaceArtinCompletionValuativeRel vF hvF
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vF.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vF.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vF.Completion ℝ≥0
  exact
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

theorem finitePlaceCompletionRingEquiv_eq_relative
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    finitePlaceCompletionRingEquiv v =
      (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv := by
  apply RingEquiv.ext
  intro x
  change
    finitePlaceCompletionRingHom v x =
      relativeFinitePlaceCompletionRingHom v x
  refine AbsoluteValue.Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      (finitePlaceCompletionRingHom_isometry v).continuous
      (relativeFinitePlaceCompletionRingHom_isometry v).continuous
  · intro a
    rw [finitePlaceCompletionRingHom_coe,
      relativeFinitePlaceCompletionRingHom_coe]
    rfl

noncomputable def finitePlaceArtinMonoidHomOfExtension
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    (v.adicCompletion K)ˣ →* (L ≃ₐ[K] L) := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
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
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  letI : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  letI : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  letI : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  letI : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
  letI : IsUltrametricDist vK.Completion :=
    finitePlaceArtinCompletionIsUltrametricDist vK hvKna
  letI : Valued vK.Completion ℝ≥0 :=
    finitePlaceArtinCompletionValued vK hvKna
  let vC : Valuation vK.Completion ℝ≥0 :=
    Valued.v
  letI : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  letI : ValuativeRel vK.Completion :=
    finitePlaceArtinCompletionValuativeRel vK hvKna
  letI : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  letI : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  letI : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  letI : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  exact
    (absoluteValueDecompositionGroup K w.1).subtype.comp
      (eD.symm.toMonoidHom.comp
        ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
          vK.Completion E).comp eK.symm.toMonoidHom))

theorem finitePlaceArtinMonoidHomOfExtension_apply
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) :
    let vK :=
      NumberField.HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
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
    let E :=
      AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    letI : IsAbelianGalois vK.Completion E :=
      LocalClassFieldTheory.localizedCompletion_isAbelianGalois
        vK hvK w
    letI : NontriviallyNormedField vK.Completion :=
      absoluteValueExtension_completionNontriviallyNormedField
        vK hvK
    letI : LocallyCompactSpace vK.Completion :=
      AbsoluteValue.Completion.locallyCompactSpace
        (finitePlaceCompletionBaseMap_isometry v)
    letI : IsUltrametricDist vK.Completion :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
          vK
          (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
            K v))
    letI : Valued vK.Completion ℝ≥0 :=
      NormedField.toValued
    let vC : Valuation vK.Completion ℝ≥0 :=
      Valued.v
    letI : vC.IsNontrivial :=
      (inferInstance :
        (NormedField.valuation
          (K := vK.Completion)).IsNontrivial)
    letI : ValuativeRel vK.Completion :=
      ValuativeRel.ofValuation vC
    letI : vC.Compatible :=
      Valuation.Compatible.ofValuation vC
    letI : ValuativeRel.IsNontrivial vK.Completion :=
      (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
        inferInstance
    letI : IsValuativeTopology vK.Completion :=
      isValuativeTopology_of_valued_ofValuation
        vK.Completion ℝ≥0
    letI : IsNonarchimedeanLocalField vK.Completion :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let eD :
        absoluteValueDecompositionGroup K w.1 ≃*
          (E ≃ₐ[vK.Completion] E) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w
    let eK :
        vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
      finitePlaceCompletionUnitsContinuousMulEquiv v
    finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w x =
      (absoluteValueDecompositionGroup K w.1).subtype
        (eD.symm
          (LocalClassFieldTheory.abelianLocalArtinMonoidHom
            vK.Completion E (eK.symm x))) := by
  rfl

noncomputable def finitePlaceLocalArtinInputMonoidHom
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →*
      (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ :=
  (finitePlaceCompletionUnitsContinuousMulEquiv v).symm.toMonoidHom

noncomputable def finitePlaceLocalArtinInput
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ :=
  finitePlaceLocalArtinInputMonoidHom v x

noncomputable abbrev finitePlaceLocalArtinCompletionValuativeRel
    (v : HeightOneSpectrum (𝓞 K)) :
    ValuativeRel
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion :=
  finitePlaceArtinCompletionValuativeRel
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

theorem
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
    (v : HeightOneSpectrum (𝓞 K)) :
    @IsNonarchimedeanLocalField
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion
      (inferInstance : Field
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
      (finitePlaceLocalArtinCompletionValuativeRel v)
      (inferInstance : TopologicalSpace
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let : IsUltrametricDist vK.Completion :=
    finitePlaceArtinCompletionIsUltrametricDist vK hvKna
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceArtinCompletionValued vK hvKna
  let : ValuativeRel vK.Completion :=
    finitePlaceLocalArtinCompletionValuativeRel v
  exact
    finitePlaceArtinCompletionIsNonarchimedeanLocalField
      vK hvKna

theorem finitePlaceLocalArtinInput_chosenLocalOrderSection_valuationMap
    (v : HeightOneSpectrum (𝓞 K)) :
    let C := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
    letI : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
    letI : IsNonarchimedeanLocalField C :=
      finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
    IsNonarchimedeanLocalField.valuationMap C
      (Additive.ofMul
        (finitePlaceLocalArtinInput v
          (FiniteIdeleGroup.chosenLocalOrderSection v 1))) = -1 := by
  let C := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  let a : (v.adicCompletion K)ˣ :=
    FiniteIdeleGroup.chosenLocalOrderSection v 1
  let x : Cˣ := finitePlaceLocalArtinInput v a
  let : IsUltrametricDist C :=
    finitePlaceArtinCompletionIsUltrametricDist
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)
  let : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let f := finitePlaceCompletionRingHom v
  have hfx : f (x : C) = (a : v.adicCompletion K) := by
    exact congrArg Units.val
      ((finitePlaceCompletionUnitsContinuousMulEquiv v).apply_symm_apply a)
  have hva : Valued.v (a : v.adicCompletion K) =
      WithZero.exp (-1 : ℤ) := by
    change Valued.v (Classical.choose
      (HeightOneSpectrum.valuedAdicCompletion_surjective K v
        (WithZero.exp (-1 : ℤ)))) = _
    exact Classical.choose_spec
      (HeightOneSpectrum.valuedAdicCompletion_surjective K v
        (WithZero.exp (-1 : ℤ)))
  have horder (y z : C) :
      ValuativeRel.valuation C y ≤ ValuativeRel.valuation C z ↔
        ‖y‖ ≤ ‖z‖ := by
    change ValuativeRel.ValueGroupWithZero.mk y 1 ≤
      ValuativeRel.ValueGroupWithZero.mk z 1 ↔ _
    rw [ValuativeRel.ValueGroupWithZero.mk_le_mk]
    simp only [Submonoid.coe_one, mul_one]
    change NormedField.valuation y ≤ NormedField.valuation z ↔ _
    simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm]
  have hlt (y z : C) :
      ValuativeRel.valuation C y < ValuativeRel.valuation C z ↔
        ‖y‖ < ‖z‖ := by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
    exact and_congr (horder y z) (not_congr (horder z y))
  have hIntegerBound (η : WithZero (Multiplicative ℤ)) (hη : η < 1) :
      η ≤ WithZero.exp (-1 : ℤ) := by
    cases η using WithZero.recZeroCoe with
    | zero => exact bot_le
    | coe d =>
        change (d : WithZero (Multiplicative ℤ)) ≤
          ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) :
            WithZero (Multiplicative ℤ))
        rw [WithZero.coe_le_coe]
        rw [← Multiplicative.toAdd_le]
        change Multiplicative.toAdd d ≤ (-1 : ℤ)
        have hd : Multiplicative.toAdd d < 0 := by
          have hd' : d < (1 : Multiplicative ℤ) := by
            simpa using hη
          exact Multiplicative.toAdd_lt.mp hd'
        omega
  have hNormInput : ‖(x : C)‖ = ‖(a : v.adicCompletion K)‖ := by
    rw [← hfx]
    exact ((finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero f) (x : C)).symm
  have hMax : ∀ δ : ValuativeRel.ValueGroupWithZero C,
      δ < 1 → δ ≤ ValuativeRel.valuation C (x : C) := by
    intro δ hδ
    obtain ⟨y, rfl⟩ := ValuativeRel.valuation_surjective δ
    have hyNorm : ‖y‖ < 1 := by
      simpa only [norm_one] using (hlt y 1).mp (by simpa using hδ)
    have hyConcrete : ‖f y‖ < 1 := by
      rw [(finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
        (map_zero f) y]
      exact hyNorm
    let q : ℝ≥0 := v.asIdeal.absNorm
    have hq : 1 < q := HeightOneSpectrum.one_lt_absNorm_nnreal v
    have hyVal : Valued.v (f y) <
        (1 : WithZero (Multiplicative ℤ)) := by
      apply (WithZeroMulInt.toNNReal_lt_one_iff hq).mp
      exact NNReal.coe_lt_coe.mp (by
        simpa only [FinitePlace.norm_def, NNReal.coe_one] using hyConcrete)
    have hyLe := hIntegerBound (Valued.v (f y)) hyVal
    have hyNormLe : ‖f y‖ ≤ ‖(a : v.adicCompletion K)‖ := by
      rw [FinitePlace.norm_def, FinitePlace.norm_def, hva]
      exact NNReal.coe_le_coe.mpr
        ((WithZeroMulInt.toNNReal_strictMono hq).monotone hyLe)
    apply (horder y (x : C)).mpr
    rw [hNormInput]
    rw [← (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero f) y]
    exact hyNormLe
  let φ := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt C
  have hφlt : φ (ValuativeRel.valuation C (x : C)) < 1 := by
    have hval : WithZero.exp (-1 : ℤ) <
        (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.exp_eq_coe_ofAdd, ← WithZero.coe_one,
        WithZero.coe_lt_coe]
      change (Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) < 1
      change (-1 : ℤ) < 0
      omega
    have hnorm : ‖(x : C)‖ < 1 := by
      rw [hNormInput, FinitePlace.norm_def, hva]
      exact_mod_cast
        (WithZeroMulInt.toNNReal_lt_one_iff
          (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr hval
    have hv : ValuativeRel.valuation C (x : C) < 1 := by
      exact (hlt (x : C) 1).mpr (by simpa only [norm_one] using hnorm)
    simpa only [map_one] using φ.strictMono hv
  have hφmax : ∀ η : WithZero (Multiplicative ℤ),
      η < 1 → η ≤ φ (ValuativeRel.valuation C (x : C)) := by
    intro η hη
    let δ := φ.symm η
    have hδ : δ < 1 := by
      simpa only [map_one] using φ.symm.strictMono hη
    have h := φ.strictMono.monotone (hMax δ hδ)
    change φ (φ.symm η) ≤ _ at h
    simpa only [φ.apply_symm_apply] using h
  have hφeq : φ (ValuativeRel.valuation C (x : C)) =
      WithZero.exp (-1 : ℤ) := by
    apply le_antisymm
    · exact hIntegerBound _ hφlt
    · apply hφmax
      rw [WithZero.exp_eq_coe_ofAdd, ← WithZero.coe_one,
        WithZero.coe_lt_coe]
      change (Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) < 1
      change (-1 : ℤ) < 0
      omega
  change IsNonarchimedeanLocalField.valuationMap C (Additive.ofMul x) = -1
  rw [IsNonarchimedeanLocalField.valuationMap_apply,
    IsNonarchimedeanLocalField.v_apply]
  change Multiplicative.toAdd
    (WithZero.unzero
      (x := φ (ValuativeRel.valuation C (x : C))) (by simp)) = -1
  rw [WithZero.toAdd_unzero_eq_log, hφeq, WithZero.log_exp]

noncomputable abbrev finitePlaceLocalArtinLocalizedAlgebra
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    Algebra vK.Completion
      (AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact inferInstance

omit [IsAbelianGalois K L] in

theorem finitePlaceLocalArtinFiniteDimensional
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    FiniteDimensional vK.Completion E := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  exact
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      vK hvK w

omit hKLfinite in

theorem finitePlaceLocalArtinIsAbelianGalois
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (_hKLfinite : FiniteDimensional K L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    IsAbelianGalois vK.Completion E := by
  let : FiniteDimensional K L := _hKLfinite
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional vK.Completion E :=
    finitePlaceLocalArtinFiniteDimensional
      (hKLfinite := _hKLfinite) v w
  exact
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w

noncomputable def finitePlaceLocalArtinMonoidHom
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    (v.adicCompletion K)ˣ →* (E ≃ₐ[vK.Completion] E) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  letI : Algebra vK.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  letI : FiniteDimensional vK.Completion E :=
    finitePlaceLocalArtinFiniteDimensional v w
  letI : IsAbelianGalois vK.Completion E :=
    finitePlaceLocalArtinIsAbelianGalois v w hKLfinite
  letI : ValuativeRel vK.Completion :=
    finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  exact
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom
      vK.Completion E).comp
        (finitePlaceLocalArtinInputMonoidHom v)

theorem finitePlaceLocalArtinMonoidHom_apply
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    letI : IsAbelianGalois vK.Completion E :=
      LocalClassFieldTheory.localizedCompletion_isAbelianGalois
        vK hvK w
    letI : NontriviallyNormedField vK.Completion :=
      absoluteValueExtension_completionNontriviallyNormedField
        vK hvK
    letI : LocallyCompactSpace vK.Completion :=
      AbsoluteValue.Completion.locallyCompactSpace
        (finitePlaceCompletionBaseMap_isometry v)
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
    letI : IsUltrametricDist vK.Completion :=
      finitePlaceArtinCompletionIsUltrametricDist vK hvKna
    letI : Valued vK.Completion ℝ≥0 :=
      finitePlaceArtinCompletionValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      finitePlaceArtinCompletionValuativeRel vK hvKna
    letI : IsNonarchimedeanLocalField vK.Completion :=
      finitePlaceArtinCompletionIsNonarchimedeanLocalField
        vK hvKna
    let eK :
        vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
      finitePlaceCompletionUnitsContinuousMulEquiv v
    finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w x =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom
        vK.Completion E (eK.symm x) := by
  rfl

theorem finitePlaceLocalArtinMonoidHom_apply_normalized
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w x =
      @LocalClassFieldTheory.abelianLocalArtinMonoidHom
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion
        (AlgebraicNumberTheory.Valuations.LocalizedCompletion
          (NumberField.HeightOneSpectrum.adicAbv K v) w)
        (inferInstance : Field
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
        (inferInstance : Field
          (AlgebraicNumberTheory.Valuations.LocalizedCompletion
            (NumberField.HeightOneSpectrum.adicAbv K v) w))
        (finitePlaceLocalArtinLocalizedAlgebra v w)
        (finitePlaceLocalArtinCompletionValuativeRel v)
        (inferInstance : TopologicalSpace
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
        (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
        (finitePlaceLocalArtinFiniteDimensional v w)
        (finitePlaceLocalArtinIsAbelianGalois v w hKLfinite)
        (finitePlaceLocalArtinInput v x) := by
  rfl

theorem finitePlaceLocalArtinMonoidHom_apply_normalized_at
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ)
    (z : AlgebraicNumberTheory.Valuations.LocalizedCompletion
      (NumberField.HeightOneSpectrum.adicAbv K v) w) :
    finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w x z =
      (@LocalClassFieldTheory.abelianLocalArtinMonoidHom
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion
        (AlgebraicNumberTheory.Valuations.LocalizedCompletion
          (NumberField.HeightOneSpectrum.adicAbv K v) w)
        (inferInstance : Field
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
        (inferInstance : Field
          (AlgebraicNumberTheory.Valuations.LocalizedCompletion
            (NumberField.HeightOneSpectrum.adicAbv K v) w))
        (finitePlaceLocalArtinLocalizedAlgebra v w)
        (finitePlaceLocalArtinCompletionValuativeRel v)
        (inferInstance : TopologicalSpace
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
        (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
        (finitePlaceLocalArtinFiniteDimensional v w)
        (finitePlaceLocalArtinIsAbelianGalois v w hKLfinite)
        (finitePlaceLocalArtinInput v x)) z := by
  exact
    congrArg (fun sigma => sigma z)
      (finitePlaceLocalArtinMonoidHom_apply_normalized
        (K := K) (L := L) v w x)

noncomputable def finitePlaceLocalToGlobalMonoidHom
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    (E ≃ₐ[vK.Completion] E) →* (L ≃ₐ[K] L) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  letI : Algebra vK.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  exact
    (absoluteValueDecompositionGroup K w.1).subtype.comp
      eD.symm.toMonoidHom

theorem finitePlaceArtinMonoidHomOfExtension_factor
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w =
      (finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w).comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w) := by
  rfl

theorem finitePlaceArtinMonoidHomOfExtension_apply_normalized
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    let eD :
        absoluteValueDecompositionGroup K w.1 ≃*
          (E ≃ₐ[vK.Completion] E) :=
      decompositionGroupEquivAlgebraicLocalizationAut vK hvK w
    finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w x =
      (absoluteValueDecompositionGroup K w.1).subtype
        (eD.symm
          (@LocalClassFieldTheory.abelianLocalArtinMonoidHom
            vK.Completion E
            (inferInstance : Field vK.Completion)
            (inferInstance : Field E)
            (finitePlaceLocalArtinLocalizedAlgebra v w)
            (finitePlaceLocalArtinCompletionValuativeRel v)
            (inferInstance : TopologicalSpace vK.Completion)
            (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
            (finitePlaceLocalArtinFiniteDimensional v w)
            (finitePlaceLocalArtinIsAbelianGalois v w hKLfinite)
            (finitePlaceLocalArtinInput v x))) := by
  rw [finitePlaceArtinMonoidHomOfExtension_factor,
    MonoidHom.comp_apply,
    finitePlaceLocalArtinMonoidHom_apply_normalized]
  rfl

noncomputable def chosenFinitePlaceArtinMonoidHom
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* (L ≃ₐ[K] L) :=
  finitePlaceArtinMonoidHomOfExtension
    (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.FullSUnitKummerExtension
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

def fullSUnitKummerExtension
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Omega :=
  KummerTheory.kummerRadicalExtension
    (K := K) (Omega := Omega) n
    (fullSUnitKummerSubgroup (K := K) n S).1

theorem exists_sUnitRoot_adjoin_eq_of_mem_fullSUnitKummerRootSet
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {beta : Omega}
    (hbeta :
      beta ∈
        KummerTheory.kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1) :
    ∃ (u : SUnitGroup (K := K) S) (alpha : Omegaˣ),
      alpha ^ (n : ℕ) =
          Units.map (algebraMap K Omega).toMonoidHom u.1 ∧
        IntermediateField.adjoin K {(alpha : Omega)} =
          IntermediateField.adjoin K {beta} := by
  have hbetaNe : beta ≠ 0 :=
    KummerTheory.kummerRootSet_ne_zero
      n (fullSUnitKummerSubgroup (K := K) n S).1 hbeta
  obtain ⟨a, hbetaPow⟩ := hbeta
  obtain ⟨u, hu, z, hz, huz⟩ :=
    Subgroup.mem_sup.mp a.property
  obtain ⟨c, hc⟩ :=
    (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hz
  let uS : SUnitGroup (K := K) S := ⟨u, hu⟩
  let betaUnit : Omegaˣ :=
    Units.mk0 beta hbetaNe
  let cOmega : Omegaˣ :=
    Units.map (algebraMap K Omega).toMonoidHom c
  let alpha : Omegaˣ := betaUnit / cOmega
  have hbetaUnitPow :
      betaUnit ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact hbetaPow
  have hcOmegaPow :
      cOmega ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom z := by
    dsimp only [cOmega]
    rw [← map_pow, hc]
  have hau : a.1 / z = u := by
    rw [← huz]
    simp
  have halphaPow :
      alpha ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom u := by
    dsimp only [alpha]
    rw [div_pow, hbetaUnitPow, hcOmegaPow, ← map_div, hau]
  refine ⟨uS, alpha, halphaPow, ?_⟩
  let Rbeta := IntermediateField.adjoin K {beta}
  let Ralpha := IntermediateField.adjoin K {(alpha : Omega)}
  have halphaMem : (alpha : Omega) ∈ Rbeta := by
    have halphaVal :
        (alpha : Omega) =
          beta / algebraMap K Omega (c : K) := by
      simp [alpha, betaUnit, cOmega]
    rw [halphaVal]
    exact Rbeta.div_mem
      (IntermediateField.subset_adjoin K {beta}
        (Set.mem_singleton beta))
      (Rbeta.algebraMap_mem (c : K))
  have hrecover : alpha * cOmega = betaUnit :=
    div_mul_cancel betaUnit cOmega
  have hbetaMem : beta ∈ Ralpha := by
    have hrecoverVal :
        (alpha : Omega) *
            algebraMap K Omega (c : K) = beta := by
      simpa [betaUnit, cOmega] using
        congrArg Units.val hrecover
    rw [← hrecoverVal]
    exact Ralpha.mul_mem
      (IntermediateField.subset_adjoin K {(alpha : Omega)}
        (Set.mem_singleton (alpha : Omega)))
      (Ralpha.algebraMap_mem (c : K))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact halphaMem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hbetaMem

theorem fullSUnitKummerExtension_isGalois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGalois K
      (fullSUnitKummerExtension (K := K) (Omega := Omega) n S) :=
  KummerTheory.kummerRadicalExtension_isGalois n
    (fullSUnitKummerSubgroup (K := K) n S).1

theorem finite_fullSUnitKummerExtension_galois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let _ : Finite Q :=
    finite_fullSUnitRadicalQuotient (K := K) n S
  let _ : Finite (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    Finite.of_injective
      (fun chi : Q →* KummerTheory.nthRootsSubgroup E (n : ℕ) =>
        (chi : Q → KummerTheory.nthRootsSubgroup E (n : ℕ)))
      DFunLike.coe_injective
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  exact Finite.of_equiv
    (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ))
    e.symm.toEquiv

theorem fullSUnitKummerExtension_finiteDimensional
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S) := by
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : Finite Gal(E/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hn hmu S
  exact IsGalois.finiteDimensional_of_finite K E

theorem exists_finset_fullSUnitKummerRootSet_adjoin_eq
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset Omega,
      (T : Set Omega) ⊆
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1 ∧
        IntermediateField.adjoin K (T : Set Omega) =
          fullSUnitKummerExtension
            (K := K) (Omega := Omega) n S := by
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  obtain ⟨theta, htheta⟩ :=
    Field.exists_primitive_element K E
  obtain ⟨T, hT, hthetaT⟩ :=
    KummerTheory.exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
      n (fullSUnitKummerSubgroup (K := K) n S).1 theta.property
  refine ⟨T, hT, ?_⟩
  let R := IntermediateField.adjoin K (T : Set Omega)
  have hRE : R ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin K
      (KummerTheory.kummerRootSet
        (K := K) (Omega := Omega) n
        (fullSUnitKummerSubgroup (K := K) n S).1)
    exact hT hx
  have hall : ∀ x : E, (x : Omega) ∈ R := by
    intro x
    have hx :
        x ∈ (⊤ : IntermediateField K E) :=
      trivial
    rw [← htheta] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
        have hy' : y = theta :=
          Set.mem_singleton_iff.mp hy
        subst y
        exact hthetaT
    | algebraMap a =>
        exact R.algebraMap_mem a
    | add x y hx hy ihx ihy =>
        exact R.add_mem ihx ihy
    | inv x hx ihx =>
        exact R.inv_mem ihx
    | mul x y hx hy ihx ihy =>
        exact R.mul_mem ihx ihy
  apply le_antisymm hRE
  intro x hx
  exact hall ⟨x, hx⟩

theorem exists_finset_fullSUnitKummerExtensionRoots_adjoin_eq_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S
    ∃ T : Finset E,
      (∀ x : E, x ∈ T →
        (x : Omega) ∈
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1) ∧
        IntermediateField.adjoin K (T : Set E) = ⊤ := by
  classical
  dsimp only
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  obtain ⟨theta, htheta⟩ :=
    Field.exists_primitive_element K E
  obtain ⟨T₀, hT₀, hthetaT₀⟩ :=
    KummerTheory.exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
      n (fullSUnitKummerSubgroup (K := K) n S).1 theta.property
  have hT₀E :
      IntermediateField.adjoin K (T₀ : Set Omega) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin K
      (KummerTheory.kummerRootSet
        (K := K) (Omega := Omega) n
        (fullSUnitKummerSubgroup (K := K) n S).1)
    exact hT₀ hx
  let toE : ↥T₀ → E :=
    fun x => ⟨x.1,
      IntermediateField.subset_adjoin K
        (KummerTheory.kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1)
        (hT₀ x.property)⟩
  let T : Finset E :=
    Finset.univ.image toE
  have hTroot :
      ∀ x : E, x ∈ T →
        (x : Omega) ∈
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1 := by
    intro x hx
    obtain ⟨y, _, hy⟩ :=
      Finset.mem_image.mp hx
    rw [← hy]
    exact hT₀ y.property
  refine ⟨T, hTroot, ?_⟩
  let R := IntermediateField.adjoin K (T : Set E)
  have hlift :
      ∀ (x : Omega)
        (hx :
          x ∈ IntermediateField.adjoin K (T₀ : Set Omega)),
        (⟨x, hT₀E hx⟩ : E) ∈ R := by
    intro x hx
    exact IntermediateField.adjoin_induction K
      (motive := fun y hy => (⟨y, hT₀E hy⟩ : E) ∈ R)
      (fun y hy => by
        let yT : ↥T₀ := ⟨y, hy⟩
        have hyT : toE yT ∈ T := by
          apply Finset.mem_image.mpr
          exact ⟨yT, Finset.mem_univ yT, rfl⟩
        have hmem : toE yT ∈ R :=
          IntermediateField.subset_adjoin K
            (T : Set E) hyT
        simpa only [toE, yT] using hmem)
      (fun a => by
        exact R.algebraMap_mem a)
      (fun _ _ _ _ ihx ihy => by
        simpa using R.add_mem ihx ihy)
      (fun _ _ ihx => by
        convert R.inv_mem ihx using 1)
      (fun _ _ _ _ ihx ihy => by
        simpa using R.mul_mem ihx ihy)
      hx
  have hthetaR : theta ∈ R := by
    simpa using hlift theta.1 hthetaT₀
  apply top_unique
  rw [← htheta]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact hthetaR

theorem card_fullSUnitKummerExtension_galois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  obtain ⟨dual⟩ :=
    KummerTheory.finiteNthRootsCharacterDuality
      (G := Q) (K := K) (L := E) n hmu
      (KummerTheory.restrictedRadicalQuotient_pow_eq_one
        n (fullSUnitKummerSubgroup (K := K) n S))
  calc
    Nat.card Gal(E/K) =
        Nat.card (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
      Nat.card_congr e.toEquiv
    _ = Nat.card Q := Nat.card_congr dual.toEquiv
    _ = (n : ℕ) ^ totalPlaceCard (K := K) S :=
      card_fullSUnitRadicalQuotient (K := K) n S hmu

set_option synthInstance.maxHeartbeats 300000 in
theorem fullSUnitKummerExtension_galois_pow_eq_one
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K)) :
    sigma ^ (n : ℕ) = 1 :=
  KummerTheory.kummerRadicalExtension_galois_pow_eq_one
    n hmu (fullSUnitKummerSubgroup (K := K) n S).1 sigma

noncomputable def
    chosenFullSUnitKummerExtensionGaloisEquivSUnitQuotient
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range := by
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  let dual :
      (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) ≃* Q :=
    Classical.choice <|
      KummerTheory.finiteNthRootsCharacterDuality
        (G := Q) (K := K) (L := E) n hmu
        (KummerTheory.restrictedRadicalQuotient_pow_eq_one
          n (fullSUnitKummerSubgroup (K := K) n S))
  exact (e.trans dual).trans
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S).symm

noncomputable def fullSUnitKummerExtensionGaloisCoordinates
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      Multiplicative (ZMod (n : ℕ)) ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
  (chosenFullSUnitKummerExtensionGaloisEquivSUnitQuotient
    (K := K) (Omega := Omega) n hn hmu S).trans
      (sUnitNthPowerQuotientCoordinates
        (K := K) S n hmu)

noncomputable def fullSUnitKummerExtensionGaloisEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      (Fin (totalPlaceCard (K := K) S) →
        Multiplicative (ZMod (n : ℕ))) := by
  let r := SUnitGroup.logRank (K := K) S
  let eFin : Fin (r + 1) ≃
      Fin (totalPlaceCard (K := K) S) :=
    finCongr
      (totalPlaceCard_eq_sUnitLogRank_add_one
        (K := K) S).symm
  let eReindex :
      (Fin (r + 1) → Multiplicative (ZMod (n : ℕ))) ≃*
        (Fin (totalPlaceCard (K := K) S) →
          Multiplicative (ZMod (n : ℕ))) :=
    { toFun := fun f i => f (eFin.symm i)
      invFun := fun f i => f (eFin i)
      left_inv := by
        intro f
        funext i
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        intro f
        funext i
        simp only [Equiv.apply_symm_apply]
      map_mul' := by
        intro f g
        rfl }
  exact
    (fullSUnitKummerExtensionGaloisCoordinates
      (K := K) (Omega := Omega) n hn hmu S).trans <|
      (multiplicativeZModProductEquivPiSucc
        (n : ℕ) r).trans eReindex

theorem fullSUnitKummerExtension_galois_moduleFree
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI : IsMulCommutative
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K) :=
      KummerTheory.kummerRadicalExtension_isMulCommutative
        n hmu (fullSUnitKummerSubgroup (K := K) n S).1
    letI : Module (ZMod (n : ℕ))
        (Additive
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n S/K)) :=
      additiveZModModuleOfPowEqOne (n : ℕ)
        (fullSUnitKummerExtension_galois_pow_eq_one
          (K := K) (Omega := Omega) n hmu S)
    Module.Free (ZMod (n : ℕ))
      (Additive
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K)) := by
  let G :=
    Gal(fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S/K)
  let _ : IsMulCommutative G :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S).1
  let _ : Module (ZMod (n : ℕ)) (Additive G) :=
    additiveZModModuleOfPowEqOne (n : ℕ)
      (fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S)
  let e :
      Additive G ≃ₗ[ZMod (n : ℕ)]
        ZMod (n : ℕ) ×
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
    additiveCoordinatesLinearEquiv (n : ℕ)
      (fullSUnitKummerExtensionGaloisCoordinates
        (K := K) (Omega := Omega) n hn hmu S)
  exact Module.Free.of_equiv e.symm

end KummerTheory
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.FiniteRadicalSupport
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

def sUnitFiniteKummerRadical
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  SUnitGroup (K := K) S ⊓
    KummerTheory.finiteKummerRadicalSubgroup
      (K := K) (L := L) n

@[simp]
theorem mem_sUnitFiniteKummerRadical_iff
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitFiniteKummerRadical (K := K) (L := L) n S ↔
      x ∈ SUnitGroup (K := K) S ∧
        ∃ beta : Lˣ,
          beta ^ (n : ℕ) =
            Units.map (algebraMap K L).toMonoidHom x :=
  Iff.rfl

def sUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.KummerSubgroup K n :=
  ⟨sUnitFiniteKummerRadical (K := K) (L := L) n S ⊔
      KummerTheory.unitNthPowersSubgroup K n,
    le_sup_right⟩

theorem sUnitKummerSubgroup_le_finiteKummerRadicalSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup (K := K) (L := L) n S).1 ≤
      KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n := by
  apply sup_le
  · exact inf_le_right
  · intro x hx
    obtain ⟨y, rfl⟩ :=
      (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hx
    exact
      (KummerTheory.mem_finiteKummerRadicalSubgroup_iff n).mpr
        ⟨Units.map (algebraMap K L).toMonoidHom y, by simp⟩

theorem sUnitGroup_mono
    {S T : Finset (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) :
    SUnitGroup (K := K) S ≤ SUnitGroup (K := K) T := by
  intro x hx
  rw [mem_SUnitGroup_iff] at hx ⊢
  intro v hvT
  exact hx v (fun hvS => hvT (hST hvS))

noncomputable def chosenUnitFiniteSupport (x : Kˣ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Classical.choose
    (IdeleGroup.exists_finset_supportedAt
      (IdeleGroup.principalIdele K x))

theorem mem_sUnitGroup_chosenUnitFiniteSupport (x : Kˣ) :
    x ∈ SUnitGroup (K := K) (chosenUnitFiniteSupport (K := K) x) := by
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hsupported :=
    Classical.choose_spec
      (IdeleGroup.exists_finset_supportedAt
        (IdeleGroup.principalIdele K x))
  have hunit :=
    (IdeleGroup.mem_supportedAt_iff
      (K := K)
      (chosenUnitFiniteSupport (K := K) x : Set _)
      (IdeleGroup.principalIdele K x)).mp hsupported v
      (by simpa using hv)
  rw [
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
      at hunit
  change
    Valued.v
        (((IdeleGroup.finiteComponent v
          (IdeleGroup.principalIdele K x) :
            (v.adicCompletion K)ˣ) :
          v.adicCompletion K)) = 1 at hunit
  rw [IdeleGroup.finiteComponent_principalIdele,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hunit
  exact hunit

omit numberFieldK in

theorem finite_chosenFiniteKummerRadicalQuotient
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Finite
      ((KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  let H :=
    Gal(L/K) →* KummerTheory.nthRootsSubgroup L (n : ℕ)
  let : Finite H :=
    Finite.of_injective
      (fun chi : H =>
        (chi : Gal(L/K) →
          KummerTheory.nthRootsSubgroup L (n : ℕ)))
      DFunLike.coe_injective
  let hbase :
      KummerTheory.NthRootsOfUnityInBase
        (K := K) (L := L) n :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := L) n hmu
  let e : D.RadicalQuotient ≃* H :=
    KummerTheory.finiteKummerCharacterEquiv n hbase
  exact Finite.of_equiv H e.symm.toEquiv

noncomputable def chosenFiniteKummerRadicalRepresentative
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).carrier :=
  Classical.choose
    ((KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).radicalQuotientMk_surjective q)

omit numberFieldK in

@[simp]
theorem chosenFiniteKummerRadicalRepresentative_spec
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).radicalQuotientMk
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q) = q :=
  Classical.choose_spec
    ((KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).radicalQuotientMk_surjective q)

noncomputable def finiteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  letI : Finite D.RadicalQuotient :=
    finite_chosenFiniteKummerRadicalQuotient
      (K := K) (L := L) n hmu
  letI : Fintype D.RadicalQuotient :=
    Fintype.ofFinite D.RadicalQuotient
  exact
    Finset.univ.biUnion fun q =>
      chosenUnitFiniteSupport (K := K)
        (chosenFiniteKummerRadicalRepresentative
          (K := K) (L := L) n q).1

noncomputable def enlargeByFiniteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  S ∪ finiteKummerRadicalSupport
    (K := K) (L := L) n hmu

theorem subset_enlargeByFiniteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    S ⊆ enlargeByFiniteKummerRadicalSupport
      (K := K) (L := L) n hmu S :=
  Finset.subset_union_left

theorem chosenFiniteKummerRadicalRepresentative_mem_enlargedSUnitGroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1 ∈
      SUnitGroup (K := K)
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S) := by
  apply sUnitGroup_mono
    (K := K)
    (S := chosenUnitFiniteSupport (K := K)
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1)
    (T := enlargeByFiniteKummerRadicalSupport
      (K := K) (L := L) n hmu S)
  · intro v hv
    apply Finset.mem_union_right
    let D :=
      KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n
    let : Finite D.RadicalQuotient :=
      finite_chosenFiniteKummerRadicalQuotient
        (K := K) (L := L) n hmu
    let : Fintype D.RadicalQuotient :=
      Fintype.ofFinite D.RadicalQuotient
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_univ q, hv⟩
  · exact mem_sUnitGroup_chosenUnitFiniteSupport
      (K := K)
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1

theorem finiteKummerRadicalSubgroup_le_enlargedSUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n ≤
      (sUnitKummerSubgroup
        (K := K) (L := L) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S)).1 := by
  intro a ha
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  let aD : D.carrier := ⟨a, ha⟩
  let q : D.RadicalQuotient := D.radicalQuotientMk aD
  let bD : D.carrier :=
    chosenFiniteKummerRadicalRepresentative
      (K := K) (L := L) n q
  have hbclass : D.radicalQuotientMk bD =
      D.radicalQuotientMk aD := by
    exact chosenFiniteKummerRadicalRepresentative_spec
      (K := K) (L := L) n q
  have habpower : aD / bD ∈ D.ambientNthPowersSubgroup := by
    exact (D.radicalQuotientMk_eq_iff aD bD).1 hbclass.symm
  obtain ⟨z, hz⟩ :=
    (D.mem_ambientNthPowersSubgroup_iff).1 habpower
  apply Subgroup.mem_sup.mpr
  refine
    ⟨bD.1,
      ⟨chosenFiniteKummerRadicalRepresentative_mem_enlargedSUnitGroup
          (K := K) (L := L) n hmu S q,
        bD.2⟩,
      z ^ (n : ℕ),
      (KummerTheory.mem_unitNthPowersSubgroup_iff n).2
        ⟨z, rfl⟩,
      ?_⟩
  change bD.1 * z ^ (n : ℕ) = aD.1
  rw [hz]
  change bD.1 * (aD.1 / bD.1) = aD.1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup
        (K := K) (L := L) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S)).1 =
      KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n :=
  le_antisymm
    (sUnitKummerSubgroup_le_finiteKummerRadicalSubgroup
      (K := K) (L := L) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := L) n hmu S))
    (finiteKummerRadicalSubgroup_le_enlargedSUnitKummerSubgroup
      (K := K) (L := L) n hmu S)

theorem sUnitKummerSubgroup_le_fullSUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup (K := K) (L := L) n S).1 ≤
      (fullSUnitKummerSubgroup (K := K) n S).1 := by
  apply sup_le
  · exact inf_le_left.trans le_sup_left
  · exact le_sup_right

omit numberFieldK in

theorem kummerRadicalExtension_mono
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    {Delta Gamma : Subgroup Kˣ}
    (h : Delta ≤ Gamma) :
    KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n Delta ≤
      KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n Gamma := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro beta ⟨a, ha⟩
  apply IntermediateField.subset_adjoin K
    (KummerTheory.kummerRootSet
      (K := K) (Omega := Omega) n Gamma)
  exact ⟨⟨a.1, h a.2⟩, ha⟩

theorem kummerRadicalExtension_enlargedSUnitKummerSubgroup_eq
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n
        (sUnitKummerSubgroup
          (K := K) (L := E) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)).1 =
      E := by
  rw [
    enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
      (K := K) (L := E) n hmu S]
  exact
    KummerTheory.kummerRadicalExtension_finiteKummerRadicalSubgroup_eq
      E n hmu hexponent

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.InfinitePlaces
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

open LocalClassFieldTheory

universe u v

section ArchimedeanNorm

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in

theorem exists_infinitePositiveSubgroup_nthRoot
    (v : InfinitePlace K)
    (n : ℕ) (hn : 0 < n)
    (x : v.Completionˣ)
    (hx : x ∈ RayClass.infinitePositiveSubgroup v) :
    ∃ y : v.Completionˣ, y ^ n = x := by
  by_cases hv : v.IsReal
  · let e : v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let eu : v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv e.toMulEquiv
    have hxpos : 0 < ((eu x : ℝˣ) : ℝ) := by
      exact
        ((RayClass.mem_infinitePositiveSubgroup_iff v x).mp hx) hv
    let yr : ℝ :=
      ((eu x : ℝˣ) : ℝ) ^ ((n : ℝ)⁻¹)
    have hyrpow :
        yr ^ n = ((eu x : ℝˣ) : ℝ) := by
      exact Real.rpow_inv_natCast_pow hxpos.le hn.ne'
    have hyrne : yr ≠ 0 := by
      intro hyr
      rw [hyr, zero_pow hn.ne'] at hyrpow
      exact (eu x).ne_zero hyrpow.symm
    let yu : ℝˣ := Units.mk0 yr hyrne
    refine ⟨eu.symm yu, ?_⟩
    apply eu.injective
    simp only [map_pow, eu.apply_symm_apply]
    apply Units.ext
    exact hyrpow
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e : v.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc
    let eu : v.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv e.toMulEquiv
    obtain ⟨z, hz⟩ :=
      IsAlgClosed.exists_pow_nat_eq
        ((eu x : ℂˣ) : ℂ) hn
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow hn.ne'] at hz
      exact (eu x).ne_zero hz.symm
    let zu : ℂˣ := Units.mk0 z hz0
    refine ⟨eu.symm zu, ?_⟩
    apply eu.injective
    simp only [map_pow, eu.apply_symm_apply]
    apply Units.ext
    exact hz

variable {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L]

def infiniteTensorDetNorm
    (v : InfinitePlace K) :
    (v.Completion ⊗[K] L)ˣ →* v.Completionˣ :=
  Units.map (Algebra.norm v.Completion)

def infiniteTensorNormSubgroup
    (v : InfinitePlace K) :
    Subgroup v.Completionˣ :=
  (infiniteTensorDetNorm (K := K) (L := L) v).range

theorem infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
    (v : InfinitePlace K) :
    RayClass.infinitePositiveSubgroup v ≤
      infiniteTensorNormSubgroup (K := K) (L := L) v := by
  intro x hx
  let n := Module.finrank K L
  have hn : 0 < n :=
    Module.finrank_pos
  obtain ⟨y, hy⟩ :=
    exists_infinitePositiveSubgroup_nthRoot
      v n hn x hx
  let z : (v.Completion ⊗[K] L)ˣ :=
    Units.map
      (algebraMap v.Completion
        (v.Completion ⊗[K] L)).toMonoidHom y
  refine ⟨z, ?_⟩
  apply Units.ext
  change
    Algebra.norm v.Completion
        (algebraMap v.Completion
          (v.Completion ⊗[K] L)
          (y : v.Completion)) =
      (x : v.Completion)
  rw [Algebra.norm_algebraMap,
    Module.finrank_baseChange]
  exact congrArg Units.val hy

end ArchimedeanNorm

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L]

theorem chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
    [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v = ⊤ := by
  apply top_unique
  intro x _
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      vK hvK w
  have hdegree :
      Module.finrank vK.Completion E = 1 := by
    simpa [finitePlaceLocalDegree, vK, w, E] using
      (finitePlaceSplitsCompletely_iff_localDegree_eq_one
        (K := K) (L := L) v).mp hsplit
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  change x ∈
    (localNormSubgroup vK.Completion E).map e.toMonoidHom
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  refine
    ⟨LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits
        vK.Completion E (e.symm x), ?_⟩
  change
    LocalFieldTheory.normUnits
        vK.Completion E
        (LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits
          vK.Completion E (e.symm x)) =
      e.symm x
  simpa [hdegree] using
    (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
      (K := vK.Completion) (L := E) (e.symm x))

theorem exists_principal_quotient_mem_localNormSubgroups
    [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    ∃ x : Kˣ,
      (∀ v : ↥S,
        IdeleGroup.finiteComponent v.1 a *
            (IdeleGroup.finiteComponent v.1
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.1) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) := by
  obtain ⟨x, hfinite, hinfinite⟩ :=
    IdeleGroup.exists_principal_quotient_mem_openAllLocalSubgroups_finset
      S a
      (fun v =>
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.1)
      (fun w => RayClass.infinitePositiveSubgroup w)
      (fun v =>
        chosenFinitePlaceLocalNormSubgroup_isOpen
          (K := K) (L := L) v.1)
      (fun w => RayClass.isOpen_infinitePositiveSubgroup w)
  refine ⟨x, hfinite, ?_⟩
  intro w
  exact
    infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
      (K := K) (L := L) w (hinfinite w)

set_option maxHeartbeats 4500000 in
theorem exists_principal_quotient_locallyNormEverywhere_of_splitsOutside
    [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (a : IdeleGroup K) :
    ∃ x : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent v a *
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) := by
  obtain ⟨x, hfinite, hinfinite⟩ :=
    exists_principal_quotient_mem_localNormSubgroups
      (K := K) (L := L) S a
  refine ⟨x, ?_, hinfinite⟩
  intro v
  by_cases hv : v ∈ S
  · exact hfinite ⟨v, hv⟩
  · rw [
      chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := L) v (hsplit v hv)]
    exact Subgroup.mem_top _
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Swap
section
open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open ClassFormation

noncomputable def freeFiniteSwap :
    CyclotomicFinitePart × Multiplicative ZHat ≃ₜ*
      Multiplicative ZHat × CyclotomicFinitePart :=
  LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivProdComm
    CyclotomicFinitePart (Multiplicative ZHat)

end KummerTheory.ProfiniteUnitDecomposition.Internal
end
end

