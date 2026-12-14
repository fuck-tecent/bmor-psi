import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book070LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book072LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book073AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- GaloisCohomology.Kummer.Concrete.RestrictedFinite
section
noncomputable section

namespace KummerTheory

section RestrictedFiniteKummer

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def restrictedNthPowersSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) : Subgroup Delta.1 :=
  (unitNthPowersSubgroup K n).comap Delta.1.subtype

@[simp] theorem mem_restrictedNthPowersSubgroup_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) {a : Delta.1} :
    a ∈ restrictedNthPowersSubgroup n Delta ↔
      ∃ b : Kˣ, b ^ (n : ℕ) = a.1 :=
  Iff.rfl

def RestrictedRadicalQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) :=
  Delta.1 ⧸ restrictedNthPowersSubgroup n Delta

instance restrictedRadicalQuotient_commGroupInstance
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    CommGroup (RestrictedRadicalQuotient n Delta) := by
  change CommGroup (Delta.1 ⧸ restrictedNthPowersSubgroup n Delta)
  infer_instance

def restrictedRadicalQuotientMulEquiv
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    RestrictedRadicalQuotient n Delta ≃*
      (Delta.1 ⧸ restrictedNthPowersSubgroup n Delta) :=
  MulEquiv.refl _

def restrictedRadicalQuotientMk
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    Delta.1 →* RestrictedRadicalQuotient n Delta :=
  QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)

@[simp]
theorem restrictedRadicalQuotientMk_eq_one_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (a : Delta.1) :
    restrictedRadicalQuotientMk n Delta a = 1 ↔
      a ∈ restrictedNthPowersSubgroup n Delta := by
  change
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) a = 1 ↔ _
  exact QuotientGroup.eq_one_iff a

@[simp]
theorem restrictedRadicalQuotientMk_eq_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (a b : Delta.1) :
    restrictedRadicalQuotientMk n Delta a =
        restrictedRadicalQuotientMk n Delta b ↔
      a / b ∈ restrictedNthPowersSubgroup n Delta := by
  change
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) a =
        (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) b ↔ _
  exact QuotientGroup.eq_iff_div_mem

theorem restrictedRadicalQuotientMk_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    Function.Surjective (restrictedRadicalQuotientMk n Delta) := by
  change Function.Surjective
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta))
  exact QuotientGroup.mk'_surjective _

theorem restrictedRadicalQuotient_inductionOn
    (n : ℕ+) (Delta : KummerSubgroup K n)
    {motive : RestrictedRadicalQuotient n Delta → Prop}
    (q : RestrictedRadicalQuotient n Delta)
    (mk : ∀ a : Delta.1,
      motive (restrictedRadicalQuotientMk n Delta a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

def restrictedRadicalQuotientLift {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (f : Delta.1 →* M)
    (hf : restrictedNthPowersSubgroup n Delta ≤ MonoidHom.ker f) :
    RestrictedRadicalQuotient n Delta →* M :=
  (QuotientGroup.lift (restrictedNthPowersSubgroup n Delta) f hf).comp
    (restrictedRadicalQuotientMulEquiv n Delta).toMonoidHom

@[simp]
theorem restrictedRadicalQuotientLift_mk {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (f : Delta.1 →* M)
    (hf : restrictedNthPowersSubgroup n Delta ≤ MonoidHom.ker f)
    (a : Delta.1) :
    restrictedRadicalQuotientLift n Delta f hf
        (restrictedRadicalQuotientMk n Delta a) = f a :=
  rfl

theorem restrictedKummerFixed
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
  nthRootsOfUnity_fixed (K := K) (L := L) n
    (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := L) n hmu)

def restrictedRadicalInclusion
    (n : ℕ+) (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Delta.1 →* (chosenFiniteKummerRadicalDatum (K := K) (L := L) n).carrier :=
  Subgroup.inclusion hDelta

def restrictedSubgroupKummerCharacter
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Delta.1 →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).kummerCharacterWithoutSection
    (restrictedKummerFixed n hmu)).comp
      (restrictedRadicalInclusion n Delta hDelta)

theorem ker_restrictedSubgroupKummerCharacter
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    MonoidHom.ker (restrictedSubgroupKummerCharacter n hmu Delta hDelta) =
      restrictedNthPowersSubgroup n Delta := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
  apply le_antisymm
  · intro a ha
    have hinc : restrictedRadicalInclusion n Delta hDelta a ∈
        MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
      simpa [restrictedSubgroupKummerCharacter, D, hfixed] using ha
    have hpowers : restrictedRadicalInclusion n Delta hDelta a ∈
        D.ambientNthPowersSubgroup := by
      rw [← D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
      exact hinc
    exact (mem_restrictedNthPowersSubgroup_iff n Delta).2
      ((D.mem_ambientNthPowersSubgroup_iff).1 hpowers)
  · intro a ha
    have hpowers : restrictedRadicalInclusion n Delta hDelta a ∈
        D.ambientNthPowersSubgroup :=
      (D.mem_ambientNthPowersSubgroup_iff).2
        ((mem_restrictedNthPowersSubgroup_iff n Delta).1 ha)
    have hker : restrictedRadicalInclusion n Delta hDelta a ∈
        MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
      rw [D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
      exact hpowers
    simpa [restrictedSubgroupKummerCharacter, D, hfixed] using hker

def restrictedQuotientKummerCharacter
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    RestrictedRadicalQuotient n Delta →*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  restrictedRadicalQuotientLift n Delta
    (restrictedSubgroupKummerCharacter n hmu Delta hDelta)
    (by rw [ker_restrictedSubgroupKummerCharacter n hmu Delta hDelta])

@[simp] theorem restrictedQuotientKummerCharacter_mk
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (a : Delta.1) :
    restrictedQuotientKummerCharacter n hmu Delta hDelta
        (restrictedRadicalQuotientMk n Delta a) =
      restrictedSubgroupKummerCharacter n hmu Delta hDelta a :=
  rfl

theorem restrictedQuotientKummerCharacter_injective
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Function.Injective (restrictedQuotientKummerCharacter n hmu Delta hDelta) := by
  intro q r hqr
  revert hqr
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun q =>
      restrictedQuotientKummerCharacter n hmu Delta hDelta q =
          restrictedQuotientKummerCharacter n hmu Delta hDelta r →
        q = r)
    n Delta q ?_
  intro a
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun r =>
      restrictedQuotientKummerCharacter n hmu Delta hDelta
          (restrictedRadicalQuotientMk n Delta a) =
          restrictedQuotientKummerCharacter n hmu Delta hDelta r →
        restrictedRadicalQuotientMk n Delta a = r)
    n Delta r ?_
  intro b hab
  apply (restrictedRadicalQuotientMk_eq_iff n Delta a b).2
  rw [← ker_restrictedSubgroupKummerCharacter n hmu Delta hDelta]
  have hab' :
      restrictedSubgroupKummerCharacter n hmu Delta hDelta a =
        restrictedSubgroupKummerCharacter n hmu Delta hDelta b := by
    exact hab
  rw [MonoidHom.mem_ker, map_div, hab']
  exact div_self' (restrictedSubgroupKummerCharacter n hmu Delta hDelta b)

def restrictedKummerTranspose
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Gal(L/K) →*
      (RestrictedRadicalQuotient n Delta →* nthRootsSubgroup L (n : ℕ)) where
  toFun sigma :=
    { toFun := fun q => restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma
      map_one' := by simp
      map_mul' := by
        intro q r
        exact congrArg (fun chi : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) => chi sigma)
          (map_mul (restrictedQuotientKummerCharacter n hmu Delta hDelta) q r) }
  map_one' := by
    apply MonoidHom.ext
    intro q
    exact map_one (restrictedQuotientKummerCharacter n hmu Delta hDelta q)
  map_mul' := by
    intro sigma tau
    apply MonoidHom.ext
    intro q
    exact map_mul (restrictedQuotientKummerCharacter n hmu Delta hDelta q) sigma tau

@[simp] theorem restrictedKummerTranspose_apply
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (sigma : Gal(L/K)) (q : RestrictedRadicalQuotient n Delta) :
    restrictedKummerTranspose n hmu Delta hDelta sigma q =
      restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma :=
  rfl

theorem restrictedKummerTranspose_fixes_root
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (sigma : Gal(L/K))
    (hsigma : restrictedKummerTranspose n hmu Delta hDelta sigma = 1)
    {beta : L}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := L) n Delta.1) :
    sigma beta = beta := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
  have hbetaNe : beta ≠ 0 := kummerRootSet_ne_zero n Delta.1 hbeta
  obtain ⟨a, ha⟩ := hbeta
  let aD : D.carrier := restrictedRadicalInclusion n Delta hDelta a
  let betaUnit : Lˣ := Units.mk0 beta hbetaNe
  have hbetaPow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom aD.1 := by
    apply Units.ext
    exact ha
  let q : RestrictedRadicalQuotient n Delta :=
    restrictedRadicalQuotientMk n Delta a
  have hvalue : restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma = 1 := by
    have happ := congrArg
      (fun chi : RestrictedRadicalQuotient n Delta →* nthRootsSubgroup L (n : ℕ) =>
        chi q) hsigma
    exact happ
  have hraw : restrictedSubgroupKummerCharacter n hmu Delta hDelta a sigma = 1 := by
    exact hvalue
  have hchosen : D.rootCharacterToMuWithoutSection aD hfixed sigma = 1 := by
    change D.rootCharacterToMuWithoutSection aD hfixed sigma = 1 at hraw
    exact hraw
  have hchosenVal : D.rootCocycle aD sigma = 1 := by
    have hval := congrArg Subtype.val hchosen
    simpa [RadicalDatum.rootCharacterToMuWithoutSection_apply,
      RadicalDatum.rootCharacter_apply] using hval
  have hquotient : rootQuotient (K := K) (L := L) betaUnit sigma = 1 := by
    rw [D.rootQuotient_eq_rootCocycle_of_same_pow hfixed aD hbetaPow sigma]
    exact hchosenVal
  have hunit : sigma • betaUnit = betaUnit :=
    (rootQuotient_eq_one_iff (K := K) (L := L) betaUnit sigma).1 hquotient
  exact congrArg Units.val hunit

theorem restrictedKummerTranspose_injective_of_adjoin
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    Function.Injective (restrictedKummerTranspose n hmu Delta hDelta) := by
  intro sigma tau hsigmaTau
  apply div_eq_one.mp
  let rho : Gal(L/K) := sigma / tau
  have hrhoTranspose : restrictedKummerTranspose n hmu Delta hDelta rho = 1 := by
    rw [show rho = sigma / tau from rfl, map_div, hsigmaTau]
    exact div_self' (restrictedKummerTranspose n hmu Delta hDelta tau)
  have hrho : rho = 1 := by
    apply AlgEquiv.ext
    intro x
    change rho x = x
    have hx : x ∈ IntermediateField.adjoin K
        (kummerRootSet (K := K) (Omega := L) n Delta.1) := by
      rw [hgenerate]
      exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
        exact restrictedKummerTranspose_fixes_root n hmu Delta hDelta rho
          hrhoTranspose hx
    | algebraMap x =>
        exact rho.commutes x
    | add x y hx hy ihx ihy =>
        rw [map_add, ihx, ihy]
    | inv x hx ihx =>
        rw [map_inv₀, ihx]
    | mul x y hx hy ihx ihy =>
        rw [map_mul, ihx, ihy]
  exact hrho

theorem restrictedRadicalQuotient_pow_eq_one
    (n : ℕ+) (Delta : KummerSubgroup K n)
    (q : RestrictedRadicalQuotient n Delta) :
    q ^ (n : ℕ) = 1 := by
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun q => q ^ (n : ℕ) = 1) n Delta q ?_
  intro a
  rw [← map_pow]
  exact (restrictedRadicalQuotientMk_eq_one_iff
    n Delta (a ^ (n : ℕ))).2
      ((mem_restrictedNthPowersSubgroup_iff n Delta).2 ⟨a.1, rfl⟩)

theorem restrictedQuotientKummerCharacter_surjective_of_adjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    Function.Surjective (restrictedQuotientKummerCharacter n hmu Delta hDelta) := by
  let G := Gal(L/K)
  let R := RestrictedRadicalQuotient n Delta
  let M := nthRootsSubgroup L (n : ℕ)
  let f : R →* (G →* M) := restrictedQuotientKummerCharacter n hmu Delta hDelta
  let t : G →* (R →* M) := restrictedKummerTranspose n hmu Delta hDelta
  have hf : Function.Injective f :=
    restrictedQuotientKummerCharacter_injective n hmu Delta hDelta
  have ht : Function.Injective t :=
    restrictedKummerTranspose_injective_of_adjoin n hmu Delta hDelta hgenerate
  let : IsMulCommutative G :=
    { is_comm := ⟨fun sigma tau => by
        apply ht
        rw [map_mul, map_mul]
        exact mul_comm (t sigma) (t tau)⟩ }
  let _ : CommGroup G :=
    CommGroup.mk (fun a b => IsMulCommutative.is_comm.comm a b)
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : Finite (G →* M) :=
    Finite.of_injective
      (fun chi : G →* M => (chi : G → M)) DFunLike.coe_injective
  let : Finite R := Finite.of_injective f hf
  let : Finite (R →* M) :=
    Finite.of_injective
      (fun chi : R →* M => (chi : R → M)) DFunLike.coe_injective
  have hRExponent : ∀ r : R, r ^ (n : ℕ) = 1 :=
    restrictedRadicalQuotient_pow_eq_one n Delta
  have hGExponent : ∀ sigma : G, sigma ^ (n : ℕ) = 1 := by
    intro sigma
    apply ht
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro r
    apply Subtype.ext
    exact (t sigma r).2
  obtain ⟨dualG⟩ := finiteNthRootsCharacterDuality
    (G := G) (K := K) (L := L) n hmu hGExponent
  obtain ⟨dualR⟩ := finiteNthRootsCharacterDuality
    (G := R) (K := K) (L := L) n hmu hRExponent
  let : Fintype G := Fintype.ofFinite G
  let : Fintype R := Fintype.ofFinite R
  let : Fintype (G →* M) := Fintype.ofFinite (G →* M)
  have hcardRG : Fintype.card R ≤ Fintype.card G :=
    Fintype.card_le_of_injective
      (fun r : R => dualG (f r)) (dualG.injective.comp hf)
  have hcardGR : Fintype.card G ≤ Fintype.card R :=
    Fintype.card_le_of_injective
      (fun sigma : G => dualR (t sigma)) (dualR.injective.comp ht)
  have hcardRHomG : Fintype.card R = Fintype.card (G →* M) := by
    calc
      Fintype.card R = Fintype.card G := Nat.le_antisymm hcardRG hcardGR
      _ = Fintype.card (G →* M) := (Fintype.card_congr dualG.toEquiv).symm
  exact hf.surjective_of_finite (Fintype.equivOfCardEq hcardRHomG)

def restrictedKummerCharacterMulEquivOfAdjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    RestrictedRadicalQuotient n Delta ≃*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective (restrictedQuotientKummerCharacter n hmu Delta hDelta)
    ⟨restrictedQuotientKummerCharacter_injective n hmu Delta hDelta,
      restrictedQuotientKummerCharacter_surjective_of_adjoin
        n hmu Delta hDelta hgenerate⟩

theorem finiteKummerRadicalSubgroup_eq_of_adjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    finiteKummerRadicalSubgroup (K := K) (L := L) n = Delta.1 := by
  apply le_antisymm
  · intro a ha
    let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
    let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
    let aD : D.carrier := ⟨a, ha⟩
    let qa : D.RadicalQuotient :=
      D.radicalQuotientMk aD
    obtain ⟨q, hq⟩ :=
      restrictedQuotientKummerCharacter_surjective_of_adjoin
        n hmu Delta hDelta hgenerate
        (D.quotientKummerCharacterWithoutSection hfixed qa)
    obtain ⟨delta, rfl⟩ :=
      restrictedRadicalQuotientMk_surjective n Delta q
    let deltaD : D.carrier := restrictedRadicalInclusion n Delta hDelta delta
    have hcharacters : D.kummerCharacterWithoutSection hfixed deltaD =
        D.kummerCharacterWithoutSection hfixed aD := by
      change D.kummerCharacterWithoutSection hfixed deltaD =
        D.kummerCharacterWithoutSection hfixed aD at hq
      exact hq
    have hclasses :
        D.radicalQuotientMk deltaD = D.radicalQuotientMk aD := by
      apply D.quotientKummerCharacterWithoutSection_injective hfixed
      simpa using hcharacters
    have hdiv : deltaD / aD ∈ D.ambientNthPowersSubgroup :=
      (D.radicalQuotientMk_eq_iff deltaD aD).1 hclasses
    obtain ⟨b, hb⟩ := (D.mem_ambientNthPowersSubgroup_iff).1 hdiv
    have hbDelta : b ^ (n : ℕ) ∈ Delta.1 :=
      Delta.2 ((mem_unitNthPowersSubgroup_iff n).2 ⟨b, rfl⟩)
    have hdeltaDiv : delta.1 / b ^ (n : ℕ) ∈ Delta.1 :=
      div_mem delta.2 hbDelta
    have hdeltaD_coe : (deltaD : Kˣ) = delta.1 := by
      exact Subgroup.coe_inclusion hDelta delta
    have haD_coe : (aD : Kˣ) = a := rfl
    have hb' : b ^ (n : ℕ) = delta.1 / a := by
      calc
        b ^ (n : ℕ) = (deltaD / aD : D.carrier) := hb
        _ = (deltaD : Kˣ) / (aD : Kˣ) := rfl
        _ = delta.1 / a := by rw [hdeltaD_coe, haD_coe]
    have haeq : a = delta.1 / b ^ (n : ℕ) := by
      rw [hb']
      exact (div_div_self' delta.1 a).symm
    rw [haeq]
    exact hdeltaDiv
  · exact hDelta

end RestrictedFiniteKummer

end KummerTheory
end
end


-- ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.FiniteLevelPrimitiveRoot
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

variable {K : Type u} [Field K]

noncomputable local instance instanceFiniteLevelPrimitiveRoot1PadicMultiplicativeLevelCoefficientUniformSpace :
    CatalanProofSupport.instanceType (@padicMultiplicativeLevelCoefficientUniformSpace) := @padicMultiplicativeLevelCoefficientUniformSpace

noncomputable local instance instanceFiniteLevelPrimitiveRoot2PadicMultiplicativeLevelTargetWithIdeal :
    CatalanProofSupport.instanceType (@padicMultiplicativeLevelTargetWithIdeal) := @padicMultiplicativeLevelTargetWithIdeal

noncomputable local instance instanceFiniteLevelPrimitiveRoot3PadicMultiplicativeLevelTargetTopologicalSpace :
    CatalanProofSupport.instanceType (@padicMultiplicativeLevelTargetTopologicalSpace) := @padicMultiplicativeLevelTargetTopologicalSpace

noncomputable local instance instanceFiniteLevelPrimitiveRoot4PadicMultiplicativeLevelTargetCompleteSpace :
    CatalanProofSupport.instanceType (@padicMultiplicativeLevelTargetCompleteSpace) := @padicMultiplicativeLevelTargetCompleteSpace

noncomputable local instance instanceFiniteLevelPrimitiveRoot5PadicMultiplicativeLevelTargetT2Space :
    CatalanProofSupport.instanceType (@padicMultiplicativeLevelTargetT2Space) := @padicMultiplicativeLevelTargetT2Space


private theorem padicMultiplicativeScalarEndomorphism_nat
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    recursiveIntertwiner
        (padicMultiplicativeLubinTateSeries_isUniformizer p)
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p)
        (fun _ : Unit =>
          (m : (padicLocalField p).valuationSubring)) =
      (1 + PowerSeries.X) ^ m - 1 := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let A :
      PowerSeries (padicLocalField p).valuationSubring :=
    (1 + PowerSeries.X) ^ m - 1
  let Eps :
      PowerSeries (padicLocalField p).valuationSubring :=
    (padicMultiplicativeLubinTateSeries p).toPowerSeries
  have hEps :
      Eps =
        PowerSeries.binomialSeries
            (padicLocalField p).valuationSubring (p : ℤ) -
          1 :=
    rfl
  have hAconstant : PowerSeries.constantCoeff A = 0 := by
    simp [A]
  have hAcoeffOne :
      PowerSeries.coeff 1 A =
        (m : (padicLocalField p).valuationSubring) := by
    dsimp only [A]
    simp only [map_sub, PowerSeries.coeff_one]
    rw [PowerSeries.coeff_one_pow]
    simp
  have hAlinear :
      HasLinearTerm A
        (fun _ : Unit =>
          (m : (padicLocalField p).valuationSubring)) := by
    rw [HasLinearTerm]
    apply MvPowerSeries.nat_le_order
    intro d hd
    have hdNat : d.degree < 2 := by
      exact_mod_cast hd
    have hdegree : d.degree = d () := by
      simp [Finsupp.degree_eq_sum]
    have hd' : d () < 2 := by omega
    by_cases hd0 : d () = 0
    · have hdeq : d = 0 := by
        apply Finsupp.ext
        intro i
        cases i
        simp [hd0]
      subst d
      change
        PowerSeries.constantCoeff A -
            MvPowerSeries.constantCoeff
              (linearForm
                (fun _ : Unit =>
                  (m : (padicLocalField p).valuationSubring))) =
          0
      rw [hAconstant, constantCoeff_linearForm, sub_self]
    · have hd1 : d () = 1 := by omega
      have hdeq : d = Finsupp.single () 1 := by
        apply Finsupp.ext
        intro i
        cases i
        simp [hd1]
      subst d
      have hlinearForm :
          linearForm
              (fun _ : Unit =>
                (m : (padicLocalField p).valuationSubring)) =
            MvPowerSeries.C
                (m : (padicLocalField p).valuationSubring) *
              MvPowerSeries.X () := by
        simp [linearForm]
      change
        PowerSeries.coeff 1 A -
            MvPowerSeries.coeff (Finsupp.single () 1)
              (linearForm
                (fun _ : Unit =>
                  (m : (padicLocalField p).valuationSubring))) =
          0
      classical
      rw [hAcoeffOne, hlinearForm, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_index_single_self_X, mul_one, sub_self]
  have hAsubst : PowerSeries.HasSubst A :=
    hAlinear.hasSubst
  have hEsubst :
      PowerSeries.HasSubst Eps := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    exact (padicMultiplicativeLubinTateSeries p).constantCoeff_eq_zero
  have hAsubstOne :
      PowerSeries.subst A
          (1 : PowerSeries (padicLocalField p).valuationSubring) =
        1 := by
    change
      PowerSeries.subst A
          (PowerSeries.C
            (1 : (padicLocalField p).valuationSubring)) =
        1
    rw [PowerSeries.subst_C]
    rfl
  have hEsubstOne :
      PowerSeries.subst Eps
          (1 : PowerSeries (padicLocalField p).valuationSubring) =
        1 := by
    change
      PowerSeries.subst Eps
          (PowerSeries.C
            (1 : (padicLocalField p).valuationSubring)) =
        1
    rw [PowerSeries.subst_C]
    rfl
  have hAone :
      1 + A = (1 + PowerSeries.X) ^ m := by
    dsimp only [A]
    ring
  have hEone :
      1 + Eps =
        (1 + PowerSeries.X) ^ p := by
    rw [hEps, PowerSeries.binomialSeries_nat (R := ℤ)]
    ring
  have hcommutes :
      PowerSeries.subst A Eps =
        PowerSeries.subst Eps A := by
    calc
      PowerSeries.subst A Eps =
          (1 + A) ^ p - 1 := by
        rw [hEps, PowerSeries.binomialSeries_nat (R := ℤ),
          PowerSeries.subst_sub hAsubst,
          PowerSeries.subst_pow hAsubst,
          PowerSeries.subst_add hAsubst,
          PowerSeries.subst_X hAsubst, hAsubstOne]
      _ = ((1 + PowerSeries.X) ^ m) ^ p - 1 := by
        rw [hAone]
      _ = (1 + PowerSeries.X) ^ (m * p) - 1 := by
        rw [← pow_mul]
      _ = (1 + PowerSeries.X) ^ (p * m) - 1 := by
        rw [mul_comm m p]
      _ = ((1 + PowerSeries.X) ^ p) ^ m - 1 := by
        rw [pow_mul]
      _ =
          (1 + Eps) ^ m - 1 := by
        rw [hEone]
      _ =
          PowerSeries.subst Eps
            ((1 +
              (PowerSeries.X :
                PowerSeries (padicLocalField p).valuationSubring)) ^ m -
              1) := by
        symm
        rw [PowerSeries.subst_sub hEsubst,
          PowerSeries.subst_pow hEsubst,
          PowerSeries.subst_add hEsubst,
          PowerSeries.subst_X hEsubst, hEsubstOne]
      _ =
          PowerSeries.subst Eps A :=
        rfl
  have hAintertwines :
      Intertwines
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p) A := by
    change
      PowerSeries.subst A Eps =
        MvPowerSeries.subst
          (fun i : Unit =>
            inVariable (padicMultiplicativeLubinTateSeries p) i) A
    calc
      PowerSeries.subst A Eps =
          PowerSeries.subst Eps A :=
        hcommutes
      _ =
          MvPowerSeries.subst
            (fun i : Unit =>
              inVariable (padicMultiplicativeLubinTateSeries p) i) A := by
        symm
        rw [PowerSeries.subst_def]
        congr 1
        funext i
        cases i
        change
          PowerSeries.subst PowerSeries.X Eps = Eps
        exact PowerSeries.X_subst Eps
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit =>
        (m : (padicLocalField p).valuationSubring))
      (recursiveIntertwiner_hasLinearTerm hπ
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p)
        (fun _ : Unit =>
          (m : (padicLocalField p).valuationSubring)))
      (recursiveIntertwiner_intertwines hπ
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p)
        (fun _ : Unit =>
          (m : (padicLocalField p).valuationSubring)))
      hAlinear hAintertwines

private theorem
    padicValuationSubring_sub_toZModPow_val_mem_maximalIdeal_pow
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicLocalField p).valuationSubring) :
    let z :=
      (padicIntEquivValuationSubring p).symm
        a
    let m := (PadicInt.toZModPow (p := p) (n + 1) z).val
    a - (m : (padicLocalField p).valuationSubring) ∈
      (padicLocalField p).toCompleteDVF.maximalIdeal ^ (n + 1) := by
  change (padicDVRValuation p).valuationSubring at a
  let e := padicIntEquivValuationSubring p
  let z : ℤ_[p] :=
    e.symm a
  let m := (PadicInt.toZModPow (p := p) (n + 1) z).val
  have hz :
      z - (m : ℤ_[p]) ∈
        Ideal.span ({(p : ℤ_[p]) ^ (n + 1)} : Set ℤ_[p]) := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    rw [map_sub, map_natCast]
    dsimp only [m]
    rw [ZMod.natCast_zmod_val, sub_self]
  have hzmax :
      z - (m : ℤ_[p]) ∈
        IsLocalRing.maximalIdeal ℤ_[p] ^ (n + 1) := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    exact hz
  have hmapped :
      e (z - (m : ℤ_[p])) ∈
        IsLocalRing.maximalIdeal
            (padicDVRValuation p).valuationSubring ^ (n + 1) :=
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      e (n + 1) (z - (m : ℤ_[p]))).2 hzmax
  change
    a - (m : (padicDVRValuation p).valuationSubring) ∈
      IsLocalRing.maximalIdeal
          (padicDVRValuation p).valuationSubring ^ (n + 1)
  simpa only [map_sub, map_natCast, e, z, m,
    RingEquiv.apply_symm_apply] using hmapped

private theorem
    padicStandardPrimitivePointIntegerAction_eq_toZModPow_val
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let m :=
      (PadicInt.toZModPow (p := p) (n + 1)
        ((padicIntEquivValuationSubring p).symm
          (u : (padicLocalField p).valuationSubring))).val
    standardLubinTatePrimitivePointIntegerAction
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n u =
      standardLubinTateEndomorphismValue
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (m : (padicLocalField p).valuationSubring) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let m :=
    (PadicInt.toZModPow (p := p) (n + 1)
      ((padicIntEquivValuationSubring p).symm
        (u : (padicLocalField p).valuationSubring))).val
  let d : (padicLocalField p).valuationSubring :=
    (u : (padicLocalField p).valuationSubring) - m
  have hd :
      d ∈ (padicLocalField p).toCompleteDVF.maximalIdeal ^ (n + 1) := by
    simpa only [d, m] using
      padicValuationSubring_sub_toZModPow_val_mem_maximalIdeal_pow p n
        (u : (padicLocalField p).valuationSubring)
  have hdzero :
      standardLubinTateEndomorphismValue hπ n d = 0 :=
    (standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
      hπ n d).2 hd
  change
    standardLubinTateEndomorphismValue hπ n
        (u : (padicLocalField p).valuationSubring) =
      standardLubinTateEndomorphismValue hπ n
        (m : (padicLocalField p).valuationSubring)
  calc
    standardLubinTateEndomorphismValue hπ n
        (u : (padicLocalField p).valuationSubring) =
        standardLubinTateEndomorphismValue hπ n
          ((m : (padicLocalField p).valuationSubring) + d) := by
      congr 1
      dsimp only [d]
      ring
    _ =
        standardLubinTateFormalAdd hπ n
          (standardLubinTateEndomorphismValue hπ n
            (m : (padicLocalField p).valuationSubring))
          (standardLubinTateEndomorphismValue hπ n d) :=
      standardLubinTateEndomorphismValue_add hπ n m d
    _ =
        standardLubinTateFormalAdd hπ n
          (standardLubinTateEndomorphismValue hπ n
            (m : (padicLocalField p).valuationSubring))
          (standardLubinTateEndomorphismValue hπ n 0) := by
      exact congrArg
        (standardLubinTateFormalAdd hπ n
          (standardLubinTateEndomorphismValue hπ n
            (m : (padicLocalField p).valuationSubring)))
        (hdzero.trans (standardLubinTateEndomorphismValue_zero hπ n).symm)
    _ =
        standardLubinTateEndomorphismValue hπ n
          ((m : (padicLocalField p).valuationSubring) + 0) :=
      (standardLubinTateEndomorphismValue_add hπ n m 0).symm
    _ =
        standardLubinTateEndomorphismValue hπ n
          (m : (padicLocalField p).valuationSubring) := by
      rw [add_zero]

private theorem padicStandardLubinTateSeries_eval_iterate
    (p : ℕ) [Fact p.Prime] (n i : ℕ) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTatePrimitivePointIterateInteger
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n i)
        (standardLubinTatePrimitivePointIterateInteger_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n i)
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries =
      standardLubinTatePrimitivePointIterateInteger
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n (i + 1) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := standardLubinTatePrimitivePointIterateInteger hπ n i
  have hpoly :
      Polynomial.eval₂ (standardLubinTateLevelCoefficientHom hπ n) x
          (standardLubinTatePolynomial (padicLocalField p) π) =
        x ^ Nat.card (padicLocalField p).residueField +
          standardLubinTateLevelCoefficientHom hπ n π * x := by
    simp only [standardLubinTatePolynomial, Polynomial.eval₂_add,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
  rw [← standardLubinTatePolynomial_toPowerSeries_eq_series hπ]
  exact (standardLubinTateLevelPowerSeriesEval_coe hπ n x
    (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n i)
    (standardLubinTatePolynomial (padicLocalField p) π)).trans
      (hpoly.trans (standardLubinTatePrimitivePointIterateInteger_succ hπ n i).symm)

private theorem
    padicStandardLubinTatePrimitivePointIterateInteger_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTatePrimitivePointIterateInteger
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n n ≠
      0 := by
  intro hzero
  have hval :=
    standardLubinTatePrimitivePointIterateInteger_addVal
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n n le_rfl
  rw [hzero, IsDiscreteValuationRing.addVal_zero] at hval
  exact ENat.top_ne_natCast _ hval

private theorem padicMultiplicativePrimitivePoint_pow_primePower
    (p : ℕ) [Fact p.Prime] (n i : ℕ) :
    (1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ i) =
      1 +
        standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTatePrimitivePointIterateInteger
            (padicMultiplicativeLubinTateSeries_isUniformizer p) n i)
          (standardLubinTatePrimitivePointIterateInteger_hasEval
            (padicMultiplicativeLubinTateSeries_isUniformizer p) n i)
          (padicStandardToMultiplicativeIntertwiner p) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let points :
      ℕ →
        {z :
            (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
          PowerSeries.HasEval z} :=
    fun j =>
      ⟨standardLubinTatePrimitivePointIterateInteger hπ n j,
        standardLubinTatePrimitivePointIterateInteger_hasEval hπ n j⟩
  let evalH :
      {z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
        PowerSeries.HasEval z} →
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
    fun z =>
      standardLubinTateLevelPowerSeriesEval hπ n z.1 z.2 H
  change
    (1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ i) =
      1 + evalH (points i)
  induction i with
  | zero =>
      have hpacked : points 0 =
          ⟨standardLubinTatePrimitivePointInteger hπ n,
            standardLubinTatePrimitivePointInteger_hasEval hπ n⟩ :=
        Subtype.ext (standardLubinTatePrimitivePointIterateInteger_zero hπ n)
      have heval : evalH (points 0) =
          evalH ⟨standardLubinTatePrimitivePointInteger hπ n,
            standardLubinTatePrimitivePointInteger_hasEval hπ n⟩ :=
        congrArg evalH hpacked
      have hbase :
          evalH ⟨standardLubinTatePrimitivePointInteger hπ n,
            standardLubinTatePrimitivePointInteger_hasEval hπ n⟩ =
            padicMultiplicativePrimitivePoint p n := by
        simp only [evalH, H, padicMultiplicativePrimitivePoint,
          standardLubinTatePrimitivePointEvaluation]
      simpa only [pow_zero, pow_one] using
        congrArg (fun z : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =>
          1 + z) (heval.trans hbase).symm
  | succ i ih =>
      let Ebar := (standardLubinTateSeries hπ).toPowerSeries
      let mappedPoint :
          {z :
              (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
            PowerSeries.HasEval z} :=
        ⟨standardLubinTateLevelPowerSeriesEval hπ n
            (points i).1 (points i).2 Ebar,
          standardLubinTateLevelPowerSeriesEval_hasEval hπ n
            (points i).1 (points i).2 Ebar
            (PowerSeries.HasSubst.of_constantCoeff_zero
              (LubinTateSeries.constantCoeff_eq_zero
                (standardLubinTateSeries hπ)))⟩
      have hfunctional :=
        padicStandardToMultiplicativeIntertwiner_eval_functionalEquation
          p n (points i).1 (points i).2
      rw [padicMultiplicativeLubinTateSeries_eval] at hfunctional
      change
        (1 + evalH (points i)) ^ p - 1 =
          evalH mappedPoint at hfunctional
      have hiterate : mappedPoint.1 = (points (i + 1)).1 :=
        padicStandardLubinTateSeries_eval_iterate p n i
      have hpacked : mappedPoint = points (i + 1) :=
        Subtype.ext hiterate
      have hfunctionalClean :
          (1 + evalH (points i)) ^ p - 1 =
            evalH (points (i + 1)) :=
        hfunctional.trans (congrArg evalH hpacked)
      have hstep :
          (1 + evalH (points i)) ^ p =
            1 + evalH (points (i + 1)) := by
        calc
          _ = evalH (points (i + 1)) + 1 :=
            sub_eq_iff_eq_add.mp hfunctionalClean
          _ = _ := add_comm _ _
      calc
        (1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ (i + 1)) =
            ((1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ i)) ^ p := by
              rw [pow_succ, pow_mul]
        _ = (1 + evalH (points i)) ^ p := by rw [ih]
        _ = 1 + evalH (points (i + 1)) := hstep

noncomputable def padicMultiplicativePrimitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n :=
  1 + (padicMultiplicativePrimitivePoint p n).val

private theorem padicMultiplicativePrimitiveRoot_unitAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    1 +
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTatePrimitivePointIntegerAction
            (padicMultiplicativeLubinTateSeries_isUniformizer p) n u)
          (standardLubinTatePrimitivePointIntegerAction_hasEval
            (padicMultiplicativeLubinTateSeries_isUniformizer p) n u)
          (padicStandardToMultiplicativeIntertwiner p)).val =
      padicMultiplicativePrimitiveRoot p n ^
        (PadicInt.toZModPow (p := p) (n + 1)
          ((padicIntEquivValuationSubring p).symm
            (u : (padicLocalField p).valuationSubring))).val := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let m :=
    (PadicInt.toZModPow (p := p) (n + 1)
      ((padicIntEquivValuationSubring p).symm
        (u : (padicLocalField p).valuationSubring))).val
  let lambda :=
    standardLubinTatePrimitivePointInteger hπ n
  let hlambda :=
    standardLubinTatePrimitivePointInteger_hasEval hπ n
  let lambdaU :=
    standardLubinTatePrimitivePointIntegerAction hπ n u
  let hlambdaU :=
    standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u
  let zetaMinusOne := padicMultiplicativePrimitivePoint p n
  let hzetaMinusOne :=
    padicMultiplicativePrimitivePoint_hasEval p n
  have hlambdaUeq :
      lambdaU =
        standardLubinTateEndomorphismValue hπ n
          (m : (padicLocalField p).valuationSubring) := by
    simpa only [lambdaU, hπ, m] using
      padicStandardPrimitivePointIntegerAction_eq_toZModPow_val p n u
  have hscalar :
      standardLubinTateLevelPowerSeriesEval hπ n
          (standardLubinTateEndomorphismValue hπ n
            (m : (padicLocalField p).valuationSubring))
          (standardLubinTateEndomorphismValue_hasEval hπ n
            (m : (padicLocalField p).valuationSubring))
          H =
        standardLubinTateLevelPowerSeriesEval hπ n
          zetaMinusOne hzetaMinusOne
          (recursiveIntertwiner hπ
            (padicMultiplicativeLubinTateSeries p)
            (padicMultiplicativeLubinTateSeries p)
            (fun _ : Unit =>
              (m : (padicLocalField p).valuationSubring))) := by
    simpa [standardLubinTateEndomorphismValue,
      padicMultiplicativePrimitivePoint,
      standardLubinTatePrimitivePointEvaluation,
      hπ, H, lambda, hlambda, zetaMinusOne, hzetaMinusOne] using
      padicStandardToMultiplicativeIntertwiner_eval_endomorphism
        p n lambda hlambda
        (m : (padicLocalField p).valuationSubring)
  have heval :
      standardLubinTateLevelPowerSeriesEval hπ n
          lambdaU hlambdaU H =
        (1 + zetaMinusOne) ^ m - 1 := by
    have eval_eq_of_point_eq
        {x y :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
        (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
        (hxy : x = y) :
        standardLubinTateLevelPowerSeriesEval hπ n x hx H =
          standardLubinTateLevelPowerSeriesEval hπ n y hy H := by
      subst y
      rfl
    calc
      standardLubinTateLevelPowerSeriesEval hπ n
          lambdaU hlambdaU H =
          standardLubinTateLevelPowerSeriesEval hπ n
            (standardLubinTateEndomorphismValue hπ n
              (m : (padicLocalField p).valuationSubring))
            (standardLubinTateEndomorphismValue_hasEval hπ n
              (m : (padicLocalField p).valuationSubring))
            H := by
        exact eval_eq_of_point_eq hlambdaU _ hlambdaUeq
      _ =
          standardLubinTateLevelPowerSeriesEval hπ n
            zetaMinusOne hzetaMinusOne
            (recursiveIntertwiner hπ
              (padicMultiplicativeLubinTateSeries p)
              (padicMultiplicativeLubinTateSeries p)
              (fun _ : Unit =>
                (m : (padicLocalField p).valuationSubring))) :=
        hscalar
      _ =
          standardLubinTateLevelPowerSeriesEval hπ n
            zetaMinusOne hzetaMinusOne
            ((1 + PowerSeries.X) ^ m - 1) := by
        rw [padicMultiplicativeScalarEndomorphism_nat]
      _ = (1 + zetaMinusOne) ^ m - 1 := by
        simp only [map_sub, map_pow, map_add, map_one]
        exact congrArg
          (fun z : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =>
            (1 + z) ^ m - 1)
          (standardLubinTateLevelPowerSeriesEval_X
            hπ n zetaMinusOne hzetaMinusOne)
  have hrootInteger :
      1 +
          standardLubinTateLevelPowerSeriesEval hπ n
            lambdaU hlambdaU H =
        (1 + zetaMinusOne) ^ m := by
    rw [heval]
    ring
  have hrootField :=
    congrArg
      (fun x :
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =>
          x.val)
      hrootInteger
  simpa [padicMultiplicativePrimitiveRoot, hπ, H, m,
    lambdaU, hlambdaU, zetaMinusOne] using hrootField

private theorem padicMultiplicativeLevelAlgEquiv_mem_valuationSubring_iff
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Gal((standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p]))
    (x : standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    x ∈ (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuation.valuationSubring ↔
      σ x ∈ (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuation.valuationSubring := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let target := standardLubinTateLevelCompleteDVF hπ n
  let L := standardLubinTateLevelField hπ n
  let : Algebra (padicLocalField p).valuationSubring target.valuationSubring :=
    (standardLubinTateLevelCoefficientHom hπ n).toAlgebra
  let : WithIdeal target.valuationSubring :=
    padicMultiplicativeLevelTargetWithIdeal
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  let : IsScalarTower
      (padicLocalField p).valuationSubring target.valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsIntegralClosure
      target.valuationSubring
      (padicLocalField p).valuationSubring L :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  have hforward
      (τ : Gal(L / ℚ_[p])) {y : L}
      (hy : y ∈ target.valuation.valuationSubring) :
      τ y ∈ target.valuation.valuationSubring := by
    have hyIntegral :
        IsIntegral (padicLocalField p).valuationSubring y :=
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := (padicLocalField p).valuationSubring)
        (B := L)).2
          ⟨⟨y, hy⟩, rfl⟩
    have hτIntegral :
        IsIntegral (padicLocalField p).valuationSubring (τ y) :=
      IsIntegral.map τ.toAlgHom hyIntegral
    rcases
        (IsIntegralClosure.isIntegral_iff
          (A := target.valuationSubring)
          (R := (padicLocalField p).valuationSubring)
          (B := L)).1 hτIntegral
      with ⟨z, hz⟩
    exact hz ▸ z.property
  constructor
  · exact hforward σ
  · intro hσx
    have hback := hforward σ.symm hσx
    simpa using hback

private noncomputable def
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Gal((standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p])) :
    (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring ≃+*
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring :=
  higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves
    (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n)
    σ.toRingEquiv
    (padicMultiplicativeLevelAlgEquiv_mem_valuationSubring_iff p n σ)

@[simp]
private theorem
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv_apply
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Gal((standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p]))
    (x : (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring) :
    (padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ x).val =
      σ x.val :=
  rfl

set_option synthInstance.maxHeartbeats 300000 in
private theorem
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Gal((standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p])) :
    Continuous (padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let target := standardLubinTateLevelCompleteDVF hπ n
  let : WithIdeal target.valuationSubring :=
    padicMultiplicativeLevelTargetWithIdeal
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  let r := padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ
  apply continuous_of_continuousAt_zero r
  rw [ContinuousAt, map_zero]
  have hadic : IsAdic target.maximalIdeal := rfl
  apply (hadic.hasBasis_nhds_zero.tendsto_right_iff).2
  intro m _
  apply (hadic.hasBasis_nhds_zero.mem_iff).2
  refine ⟨m, trivial, ?_⟩
  intro x hx
  exact
    (higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
      target σ.toRingEquiv
      (padicMultiplicativeLevelAlgEquiv_mem_valuationSubring_iff p n σ)
      m x).2 hx

private theorem
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv_comp_coefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Gal((standardLubinTateLevelField
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p])) :
    (padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ :
        (standardLubinTateLevelCompleteDVF
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring →+*
        (standardLubinTateLevelCompleteDVF
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring).comp
      (standardLubinTateLevelCoefficientHom
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) =
      standardLubinTateLevelCoefficientHom
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n := by
  ext a : 1
  apply Subtype.ext
  simp only [RingHom.comp_apply]
  exact σ.commutes (a : ℚ_[p])

private theorem
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv_primitivePointEvaluation
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n
        ((standardLubinTateUnitParameterEquivGal
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u))⁻¹)
        (padicMultiplicativePrimitivePoint p n) =
      standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTatePrimitivePointIntegerAction
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n u⁻¹)
        (standardLubinTatePrimitivePointIntegerAction_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n u⁻¹)
        (padicStandardToMultiplicativeIntertwiner p) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let target := standardLubinTateLevelCompleteDVF hπ n
  let L := standardLubinTateLevelField hπ n
  let σ : Gal(L / ℚ_[p]) :=
    (standardLubinTateUnitParameterEquivGal
      (padicLocalField p) hπ n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u))⁻¹
  let r := padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ
  let H := padicStandardToMultiplicativeIntertwiner p
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let lambdaInv := standardLubinTatePrimitivePointIntegerAction hπ n u⁻¹
  let hlambdaInv :=
    standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u⁻¹
  let zetaMinusOne := padicMultiplicativePrimitivePoint p n
  let : WithIdeal target.valuationSubring :=
    padicMultiplicativeLevelTargetWithIdeal
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  letI : UniformSpace target.valuationSubring := WithIdeal.instUniformSpace target.valuationSubring
  letI : TopologicalSpace target.valuationSubring :=
    (WithIdeal.instUniformSpace target.valuationSubring).toTopologicalSpace
  have hrLambda : r lambda = lambdaInv := by
    apply Subtype.ext
    rw [padicMultiplicativeLevelAutomorphismIntegerRingEquiv_apply]
    change
      σ (standardLubinTateLevelGenerator hπ n) =
        standardLubinTatePrimitiveLevelAction hπ n u⁻¹
    simpa only [σ, standardLubinTateLevelGenerator] using
      standardLubinTateUnitParameterEquivGal_inv_class_apply_gen
        (padicLocalField p) hπ n u
  have hcoeffContinuous :
      @Continuous
        (padicLocalField p).valuationSubring
        target.valuationSubring
        (padicMultiplicativeLevelCoefficientUniformSpace
          (padicLocalField p)).toTopologicalSpace
        (inferInstance : UniformSpace target.valuationSubring).toTopologicalSpace
        (standardLubinTateLevelCoefficientHom hπ n) := by
    change @Continuous
      (padicLocalField p).valuationSubring target.valuationSubring ⊥ (inferInstance : UniformSpace target.valuationSubring).toTopologicalSpace _
    exact
      @continuous_of_discreteTopology
        (padicLocalField p).valuationSubring
        ⊥
        (discreteTopology_bot (padicLocalField p).valuationSubring)
        target.valuationSubring
        _
        (standardLubinTateLevelCoefficientHom hπ n)
  let : T2Space target.valuationSubring :=
    padicMultiplicativeLevelTargetT2Space
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  let : CompleteSpace target.valuationSubring :=
    padicMultiplicativeLevelTargetCompleteSpace
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  have hcomp :=
    PowerSeries.comp_eval₂
      (R := (padicLocalField p).valuationSubring)
      (S := target.valuationSubring)
      (φ := standardLubinTateLevelCoefficientHom hπ n)
      (a := lambda)
      hcoeffContinuous
      (standardLubinTatePrimitivePointInteger_hasEval hπ n)
      (ε := (r : target.valuationSubring →+* target.valuationSubring))
      (padicMultiplicativeLevelAutomorphismIntegerRingEquiv_continuous p n σ)
  have happ := congrArg (fun f => f H) hcomp
  rw [padicMultiplicativeLevelAutomorphismIntegerRingEquiv_comp_coefficientHom
    p n σ] at happ
  have hrLambdaRing :
      (r : target.valuationSubring →+* target.valuationSubring) lambda =
        lambdaInv :=
    hrLambda
  rw [hrLambdaRing] at happ
  change
    r zetaMinusOne =
      standardLubinTateLevelPowerSeriesEval hπ n lambdaInv hlambdaInv H
  simpa [zetaMinusOne, padicMultiplicativePrimitivePoint,
    standardLubinTatePrimitivePointEvaluation,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, Function.comp_apply,
    target, lambda, H] using happ

theorem padicMultiplicativePrimitiveRoot_galoisAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (standardLubinTateUnitParameterEquivGal
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u))⁻¹
        (padicMultiplicativePrimitiveRoot p n) =
      padicMultiplicativePrimitiveRoot p n ^
        (PadicInt.toZModPow (p := p) (n + 1)
          ((padicIntEquivValuationSubring p).symm
            ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring))).val := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let target := standardLubinTateLevelCompleteDVF hπ n
  let L := standardLubinTateLevelField hπ n
  let σ : Gal(L / ℚ_[p]) :=
    (standardLubinTateUnitParameterEquivGal
      (padicLocalField p) hπ n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u))⁻¹
  let r := padicMultiplicativeLevelAutomorphismIntegerRingEquiv p n σ
  let H := padicStandardToMultiplicativeIntertwiner p
  let lambdaInv :=
    standardLubinTatePrimitivePointIntegerAction hπ n u⁻¹
  let hlambdaInv :=
    standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u⁻¹
  let zetaMinusOne := padicMultiplicativePrimitivePoint p n
  have hσOneAdd (x : L) : σ (1 + x) = 1 + σ x := by
    calc
      σ (1 + x) = σ 1 + σ x := σ.map_add 1 x
      _ = 1 + σ x := congrArg (fun y : L => y + σ x) σ.map_one
  have hrApply (x : target.valuationSubring) :
      (r x).val = σ x.val :=
    padicMultiplicativeLevelAutomorphismIntegerRingEquiv_apply p n σ x
  have hrEval :
      r zetaMinusOne =
        standardLubinTateLevelPowerSeriesEval hπ n
          lambdaInv hlambdaInv H := by
    exact
      padicMultiplicativeLevelAutomorphismIntegerRingEquiv_primitivePointEvaluation
        p n u
  change
    σ (padicMultiplicativePrimitiveRoot p n) =
      padicMultiplicativePrimitiveRoot p n ^
        (PadicInt.toZModPow (p := p) (n + 1)
          ((padicIntEquivValuationSubring p).symm
            ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring))).val
  calc
    σ (padicMultiplicativePrimitiveRoot p n) =
        σ (1 + zetaMinusOne.val) := by
      rfl
    _ = 1 + σ zetaMinusOne.val :=
      hσOneAdd zetaMinusOne.val
    _ = 1 + (r zetaMinusOne).val := by
      rw [hrApply]
    _ =
        1 +
          (standardLubinTateLevelPowerSeriesEval hπ n
            lambdaInv hlambdaInv H).val := by
      rw [hrEval]
    _ =
        padicMultiplicativePrimitiveRoot p n ^
          (PadicInt.toZModPow (p := p) (n + 1)
            ((padicIntEquivValuationSubring p).symm
              ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
                (padicLocalField p).valuationSubring))).val := by
      simpa only [hπ, H, lambdaInv, hlambdaInv] using
        padicMultiplicativePrimitiveRoot_unitAction p n u⁻¹

theorem padicMultiplicativePrimitiveRoot_unitParameterGaloisAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    standardLubinTateUnitParameterEquivGal
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u)
        (padicMultiplicativePrimitiveRoot p n) =
      padicMultiplicativePrimitiveRoot p n ^
        (PadicInt.toZModPow (p := p) (n + 1)
          ((padicIntEquivValuationSubring p).symm
            ((u : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring))).val := by
  simpa only [map_inv, inv_inv] using
    padicMultiplicativePrimitiveRoot_galoisAction p n u⁻¹

theorem padicMultiplicativePrimitiveRoot_isPrimitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsPrimitiveRoot (padicMultiplicativePrimitiveRoot p n) (p ^ (n + 1)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let iteratePoint :=
    standardLubinTatePrimitivePointIterateInteger hπ n
  have hfinalInteger :
      (1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ (n + 1)) = 1 := by
    have hpow :=
      padicMultiplicativePrimitivePoint_pow_primePower p n (n + 1)
    have hevalZero :
        standardLubinTateLevelPowerSeriesEval hπ n
            (iteratePoint (n + 1))
            (standardLubinTatePrimitivePointIterateInteger_hasEval
              hπ n (n + 1)) H =
          0 := by
      have hpoint :
          iteratePoint (n + 1) = 0 := by
        simpa only [iteratePoint,
          standardLubinTatePrimitivePointIterateInteger,
          standardLubinTateLevelCoefficientHom] using
          standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero hπ n
      let evalForward :
          {z :
              (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
            PowerSeries.HasEval z} →
            (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
        fun z =>
          standardLubinTateLevelPowerSeriesEval hπ n z.1 z.2 H
      have hpacked :
          (⟨iteratePoint (n + 1),
              standardLubinTatePrimitivePointIterateInteger_hasEval
                hπ n (n + 1)⟩ :
              {z :
                  (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
                PowerSeries.HasEval z}) =
            ⟨0, PowerSeries.HasEval.zero⟩ :=
        Subtype.ext hpoint
      exact
        (congrArg evalForward hpacked).trans
          (padicStandardToMultiplicativeIntertwiner_eval_zero p n)
    calc
      _ = 1 +
          standardLubinTateLevelPowerSeriesEval hπ n
            (iteratePoint (n + 1))
            (standardLubinTatePrimitivePointIterateInteger_hasEval
              hπ n (n + 1)) H := hpow
      _ = 1 := by rw [hevalZero, add_zero]
  have hfinal :
      padicMultiplicativePrimitiveRoot p n ^ (p ^ (n + 1)) = 1 := by
    simpa [padicMultiplicativePrimitiveRoot] using
      congrArg
        (fun z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =>
            z.val)
        hfinalInteger
  have hprevious :
      ¬padicMultiplicativePrimitiveRoot p n ^ (p ^ n) = 1 := by
    intro hpower
    have hpowerInteger :
        (1 + padicMultiplicativePrimitivePoint p n) ^ (p ^ n) = 1 := by
      apply Subtype.ext
      simpa [padicMultiplicativePrimitiveRoot] using hpower
    have hiterateEvaluation :
        standardLubinTateLevelPowerSeriesEval hπ n (iteratePoint n)
            (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n n) H =
          0 := by
      have hpow :=
        padicMultiplicativePrimitivePoint_pow_primePower p n n
      rw [hpowerInteger] at hpow
      have hsub := congrArg
        (fun z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =>
            z - 1)
        hpow
      simpa using hsub.symm
    have hiterateZero : iteratePoint n = 0 := by
      apply padicStandardToMultiplicativeIntertwiner_eval_injective
        p n
        (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n n)
        PowerSeries.HasEval.zero
      simpa [H, padicStandardToMultiplicativeIntertwiner_eval_zero] using
        hiterateEvaluation
    exact
      padicStandardLubinTatePrimitivePointIterateInteger_ne_zero p n
        hiterateZero
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_eq_prime_pow hprevious hfinal

end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.InfiniteInverse
section
noncomputable section

namespace KummerTheory

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

section FiniteSupportField

variable (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
  (hT : (T : Set Omega) ⊆
    kummerRootSet (K := K) (Omega := Omega) n Delta.1)

def finiteSupportField : IntermediateField K Omega :=
  IntermediateField.adjoin K (T : Set Omega)

theorem admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup :
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ≤
      finiteKummerRadicalSubgroup
        (K := K) (L := finiteSupportField (K := K) T) n := by
  apply sup_le
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_unitNthPowersSubgroup_iff n).1 ha
    refine ⟨Units.map
      (algebraMap K (finiteSupportField (K := K) T)).toMonoidHom b, ?_⟩
    rw [← map_pow, hb]
  · rw [chosenFiniteSupportCoefficientSubgroup, Subgroup.closure_le]
    intro a ha
    change a ∈ chosenFiniteSupportCoefficientSet
      (K := K) (Omega := Omega) n Delta.1 T hT at ha
    classical
    rw [chosenFiniteSupportCoefficientSet] at ha
    obtain ⟨root, _, rfl⟩ := Finset.mem_image.1 ha
    let rootL : finiteSupportField (K := K) T :=
      ⟨root.1, IntermediateField.subset_adjoin K (T : Set Omega) root.property⟩
    have hroot_ne : rootL ≠ 0 := by
      intro hzero
      apply kummerRootSet_ne_zero n Delta.1 (hT root.property)
      exact congrArg Subtype.val hzero
    refine ⟨Units.mk0 rootL hroot_ne, ?_⟩
    apply Units.ext
    apply Subtype.ext
    exact chosenFiniteSupportCoefficient_pow n Delta.1 T hT root

theorem finiteSupportField_finiteDimensional :
    ((T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) →
      FiniteDimensional K (finiteSupportField (K := K) T) := by
  intro hT'
  apply IntermediateField.finiteDimensional_adjoin
  intro root hroot
  apply IsIntegral.of_pow n.pos
  obtain ⟨a, ha⟩ := hT' hroot
  rw [ha]
  exact isIntegral_algebraMap

theorem kummerRootSet_admissibleFiniteSupport_subset
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRootSet (K := K) (Omega := Omega) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 ≤
      finiteSupportField (K := K) T := by
  intro beta hbeta
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := Omega) n Delta T hT
  let L0 := finiteSupportField (K := K) T
  have hbeta_ne : beta ≠ 0 :=
    kummerRootSet_ne_zero n Delta0.1 hbeta
  obtain ⟨a, hbeta_pow⟩ := hbeta
  have ha_radical : a.1 ∈ finiteKummerRadicalSubgroup (K := K) (L := L0) n :=
    admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup n Delta T hT a.property
  obtain ⟨gamma, hgamma_pow⟩ := ha_radical
  let gammaOmega : Omegaˣ := Units.map L0.val.toMonoidHom gamma
  let betaUnit : Omegaˣ := Units.mk0 beta hbeta_ne
  have hbetaUnit_pow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact hbeta_pow
  have hgammaOmega_pow : gammaOmega ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact congrArg L0.val (congrArg Units.val hgamma_pow)
  have hratio_pow : (betaUnit / gammaOmega) ^ (n : ℕ) = 1 := by
    rw [div_pow, hbetaUnit_pow, hgammaOmega_pow]
    exact div_self' _
  let hbase : NthRootsOfUnityInBase (K := K) (L := Omega) n :=
    nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := Omega) n hmu
  obtain ⟨zeta, hzeta⟩ := hbase (betaUnit / gammaOmega) hratio_pow
  have hbeta_eq : betaUnit =
      Units.map (algebraMap K Omega).toMonoidHom zeta * gammaOmega := by
    rw [hzeta]
    exact (div_mul_cancel betaUnit gammaOmega).symm
  have hbeta_val := congrArg Units.val hbeta_eq
  change (betaUnit : Omega) ∈ L0
  rw [hbeta_val]
  exact L0.mul_mem (L0.algebraMap_mem (zeta : K)) gamma.1.property

theorem kummerRadicalExtension_admissibleFiniteSupport_eq
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRadicalExtension (K := K) (Omega := Omega) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 =
      finiteSupportField (K := K) T := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr
      (kummerRootSet_admissibleFiniteSupport_subset n Delta T hT hmu)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro root hroot
    apply IntermediateField.subset_adjoin K
    exact finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT ⟨root, hroot⟩

theorem finiteSupportField_isGalois
    [IsSepClosure K Omega]
    (hT' : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    IsGalois K (finiteSupportField (K := K) T) := by
  rw [← kummerRadicalExtension_admissibleFiniteSupport_eq n Delta T hT' hmu]
  exact kummerRadicalExtension_isGalois n
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT').1

theorem finiteSupportField_internalRoots_adjoin_eq_top :
    IntermediateField.adjoin K
      (kummerRootSet
        (K := K) (Omega := finiteSupportField (K := K) T) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1) = ⊤ := by
  let L0 := finiteSupportField (K := K) T
  let R : IntermediateField K L0 := IntermediateField.adjoin K
    (kummerRootSet (K := K) (Omega := L0) n
      (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1)
  apply top_unique
  intro x _
  have hall : ∀ y : Omega, ∀ hy : y ∈ L0, (⟨y, hy⟩ : L0) ∈ R := by
    intro y hy
    change y ∈ IntermediateField.adjoin K (T : Set Omega) at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem root hroot =>
        apply IntermediateField.subset_adjoin K
        obtain ⟨a, ha⟩ :=
          finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT ⟨root, hroot⟩
        refine ⟨a, ?_⟩
        apply Subtype.ext
        exact ha
    | algebraMap a => exact R.algebraMap_mem a
    | add x y hx hy ihx ihy => exact R.add_mem ihx ihy
    | inv x hx ihx => exact R.inv_mem ihx
    | mul x y hx hy ihx ihy => exact R.mul_mem ihx ihy
  exact hall x.1 x.property

end FiniteSupportField

section InfiniteInverse

variable [IsSepClosure K Omega]

theorem finiteKummerRadicalSubgroup_kummerRadicalExtension_le
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    finiteKummerRadicalSubgroup
        (K := K)
        (L := kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1) n ≤
      Delta.1 := by
  intro a ha
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  obtain ⟨betaE, hbetaE_pow⟩ := ha
  let beta : Omega := (betaE.1 : Omega)
  have hbeta_mem : beta ∈ E := betaE.1.property
  obtain ⟨T, hT, hbetaT, hDelta0, _, _⟩ :=
    exists_admissibleFiniteKummerSupport n Delta hbeta_mem
  let L0 := finiteSupportField (K := K) T
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := Omega) n Delta T hT
  let betaL0 : L0 := ⟨beta, hbetaT⟩
  have hbeta_ne : beta ≠ 0 := by
    intro hzero
    apply betaE.ne_zero
    apply Subtype.ext
    exact hzero
  have hbetaL0_ne : betaL0 ≠ 0 := by
    intro hzero
    apply hbeta_ne
    exact congrArg Subtype.val hzero
  have haL0 : a ∈ finiteKummerRadicalSubgroup (K := K) (L := L0) n := by
    refine ⟨Units.mk0 betaL0 hbetaL0_ne, ?_⟩
    apply Units.ext
    apply Subtype.ext
    have hpowOmega := congrArg E.val (congrArg Units.val hbetaE_pow)
    change beta ^ (n : ℕ) = algebraMap K Omega (a : K)
    simpa [beta, E] using hpowOmega
  let : FiniteDimensional K L0 :=
    finiteSupportField_finiteDimensional n Delta T hT
  let : IsGalois K L0 :=
    finiteSupportField_isGalois n Delta T hT hmu
  have hradical :
      finiteKummerRadicalSubgroup (K := K) (L := L0) n = Delta0.1 :=
    finiteKummerRadicalSubgroup_eq_of_adjoin
      (K := K) (L := L0) n hmu Delta0
      (admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup n Delta T hT)
      (finiteSupportField_internalRoots_adjoin_eq_top n Delta T hT)
  apply hDelta0
  rw [← hradical]
  exact haL0

theorem finiteKummerRadicalSubgroup_kummerRadicalExtension_eq
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    finiteKummerRadicalSubgroup
        (K := K)
        (L := kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1) n =
      Delta.1 := by
  apply le_antisymm
  · exact finiteKummerRadicalSubgroup_kummerRadicalExtension_le
      n hmu Delta
  · exact le_finiteKummerRadicalSubgroup_kummerRadicalExtension
      n hn Delta.1

end InfiniteInverse

end KummerTheory
end
end


-- ValuedFieldTheory.LocalField.GroupTheory.PowerIndex
section
noncomputable section

namespace LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField
open scoped Int

section NthPowers

universe uG uH uU

variable (G : Type uG) (H : Type uH) (U : Type uU)
variable [CommGroup G] [CommGroup H] [CommGroup U]

@[simp]
theorem powMonoidHom_range_one_mem (n : ℕ) :
    (1 : G) ∈ (powMonoidHom n : G →* G).range := by
  rw [MonoidHom.mem_range]
  exact ⟨1, one_pow n⟩

theorem powMonoidHom_range_index_le (H : Subgroup G) :
    (powMonoidHom H.index : G →* G).range ≤ H := by
  intro x hx
  obtain ⟨y, rfl⟩ := (MonoidHom.mem_range (G := G)).1 hx
  exact H.pow_index_mem y

theorem card_nthPowerQuotient_eq_nthPowerKernel
    [Finite G] (n : ℕ) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card ((powMonoidHom n : G →* G).ker) := by
  change ((powMonoidHom n : G →* G)).range.index = Nat.card ((powMonoidHom n : G →* G)).ker
  rw [Subgroup.index_range]

def nthPowerKernelEquivOfMulEquiv (n : ℕ) (e : G ≃* H) :
    (powMonoidHom n : G →* G).ker ≃* (powMonoidHom n : H →* H).ker where
  toFun x :=
    ⟨e (x : G), by
      have hx : (x : G) ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 x.property
      change (e (x : G)) ^ n = 1
      simpa [map_pow] using congrArg e hx⟩
  invFun y :=
    ⟨e.symm (y : H), by
      have hy : (y : H) ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 y.property
      change (e.symm (y : H)) ^ n = 1
      simpa [map_pow] using congrArg e.symm hy⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_mul' x y := by
    ext
    simp

theorem powMonoidHom_range_map (n : ℕ) (e : G ≃* H) :
    ((powMonoidHom n : G →* G).range).map e.toMonoidHom = (powMonoidHom n : H →* H).range := by
  exact e.map_range_powMonoidHom n

theorem powMonoidHom_ker_map (n : ℕ) (e : G ≃* H) :
    ((powMonoidHom n : G →* G).ker).map e.toMonoidHom =
      (powMonoidHom n : H →* H).ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (MonoidHom.mem_ker (G := H)).2 (by
      have hxpow : x ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 hx
      change (e.toMonoidHom x) ^ n = 1
      simpa [map_pow] using congrArg e hxpow)
  · intro hy
    refine ⟨e.symm y, ?_, ?_⟩
    · exact (MonoidHom.mem_ker (G := G)).2 (by
      have hypow : y ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 hy
      change (e.symm y) ^ n = 1
      simpa [map_pow] using congrArg e.symm hypow)
    · simp

theorem finite_nthPowerKernel_of_injective
    (n : ℕ) (f : G →* H) (hf : Function.Injective f)
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Finite ((powMonoidHom n : G →* G).ker) := by
  let mapKernel : (powMonoidHom n : G →* G).ker →
      (powMonoidHom n : H →* H).ker := fun x =>
    ⟨f x, (MonoidHom.mem_ker (G := H)).2 (by
      have hx : (x : G) ^ n = 1 := by
        simpa only [powMonoidHom_apply] using
          (MonoidHom.mem_ker (G := G)).1 x.property
      rw [powMonoidHom_apply, ← map_pow, hx, map_one])⟩
  exact Finite.of_injective mapKernel fun x y hxy => by
    apply Subtype.ext
    exact hf (congrArg Subtype.val hxy)

theorem powMonoidHom_ker_units_eq_rootsOfUnity
    (R : Type*) [CommRing R] (n : ℕ) :
    (powMonoidHom n : Rˣ →* Rˣ).ker = rootsOfUnity n R := by
  ext x
  exact MonoidHom.mem_ker

noncomputable instance finite_powMonoidHom_ker_units
    (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] :
    Finite ((powMonoidHom n : Rˣ →* Rˣ).ker) := by
  rw [powMonoidHom_ker_units_eq_rootsOfUnity]
  infer_instance

def nthPowerQuotientEquivOfMulEquiv (n : ℕ) (e : G ≃* H) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr ((powMonoidHom n : G →* G).range) ((powMonoidHom n : H →* H).range) e
    (powMonoidHom_range_map G H n e)

@[simp]
theorem nthPowerQuotientEquivOfMulEquiv_mk (n : ℕ) (e : G ≃* H) (x : G) :
    nthPowerQuotientEquivOfMulEquiv G H n e
        (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x) =
      QuotientGroup.mk' ((powMonoidHom n : H →* H).range) (e x) :=
  rfl

theorem finite_nthPowerQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* H)
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) :=
  Finite.of_equiv
    (H ⧸ (powMonoidHom n : H →* H).range)
    (nthPowerQuotientEquivOfMulEquiv G H n e).symm.toEquiv

def nthPowerKernelProductEquiv (n : ℕ) :
    (powMonoidHom n : (G × H) →* (G × H)).ker ≃*
      (powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker where
  toFun x :=
    (⟨(x : G × H).1, by
        have hx : (x : G × H) ^ n = 1 :=
          (MonoidHom.mem_ker (G := G × H)).1 x.property
        have hfst := congrArg Prod.fst hx
        simpa using hfst⟩,
      ⟨(x : G × H).2, by
        have hx : (x : G × H) ^ n = 1 :=
          (MonoidHom.mem_ker (G := G × H)).1 x.property
        have hsnd := congrArg Prod.snd hx
        simpa using hsnd⟩)
  invFun x :=
    ⟨((x.1 : G), (x.2 : H)), by
      have hx₁ : (x.1 : G) ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 x.1.property
      have hx₂ : (x.2 : H) ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 x.2.property
      change (((x.1 : G), (x.2 : H)) : G × H) ^ n = 1
      ext <;> simp [hx₁, hx₂]⟩
  left_inv x := by
    ext <;> rfl
  right_inv x := by
    ext <;> rfl
  map_mul' x y := by
    ext <;> rfl

noncomputable instance finite_powMonoidHom_ker_prod (n : ℕ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Finite ((powMonoidHom n : (G × H) →* (G × H)).ker) :=
  Finite.of_equiv
    ((powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker)
    (nthPowerKernelProductEquiv G H n).symm.toEquiv

theorem cardinal_mk_nthPowerKernelProduct (n : ℕ) :
    Cardinal.mk ((powMonoidHom n : (G × H) →* (G × H)).ker) =
      Cardinal.mk
        ((powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker) :=
  Cardinal.mk_congr (nthPowerKernelProductEquiv G H n).toEquiv

theorem card_nthPowerKernelProduct (n : ℕ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Nat.card ((powMonoidHom n : (G × H) →* (G × H)).ker) =
      Nat.card ((powMonoidHom n : G →* G).ker) *
        Nat.card ((powMonoidHom n : H →* H).ker) := by
  rw [Nat.card_congr (nthPowerKernelProductEquiv G H n).toEquiv,
    Nat.card_prod]

theorem card_nthPowerKernel_eq_mul_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)]
    [Finite ((powMonoidHom n : U →* U).ker)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card ((powMonoidHom n : H →* H).ker) *
        Nat.card ((powMonoidHom n : U →* U).ker) := by
  calc
    Nat.card ((powMonoidHom n : G →* G).ker) =
        Nat.card ((powMonoidHom n : (H × U) →* (H × U)).ker) := by
      rw [Nat.card_congr
        (nthPowerKernelEquivOfMulEquiv G (H × U) n e).toEquiv]
    _ =
        Nat.card ((powMonoidHom n : H →* H).ker) *
          Nat.card ((powMonoidHom n : U →* U).ker) :=
      card_nthPowerKernelProduct H U n

theorem cardinal_mk_nthPowerKernel_eq_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U) :
    Cardinal.lift.{max uH uU, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, max uH uU} (Cardinal.mk
        ((powMonoidHom n : H →* H).ker × (powMonoidHom n : U →* U).ker)) :=
  Cardinal.mk_congr_lift
    ((nthPowerKernelEquivOfMulEquiv G (H × U) n e).trans
      (nthPowerKernelProductEquiv H U n)).toEquiv

def nthPowerProductQuotientHom (n : ℕ) :
    G × H →* (G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range) where
  toFun x :=
    (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1,
      QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem nthPowerProductQuotientHom_surjective (n : ℕ) :
    Function.Surjective (nthPowerProductQuotientHom G H n) := by
  intro q
  rcases q with ⟨qG, qH⟩
  refine Quotient.inductionOn' qG ?_
  intro g
  refine Quotient.inductionOn' qH ?_
  intro h
  exact ⟨(g, h), rfl⟩

theorem nthPowerProductQuotientHom_ker (n : ℕ) :
    (nthPowerProductQuotientHom G H n).ker =
      (powMonoidHom n : (G × H) →* (G × H)).range := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    change
      (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1,
        QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2) = 1 at hx
    have hxG :
        QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1 = 1 :=
      congrArg Prod.fst hx
    have hxH :
        QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2 = 1 :=
      congrArg Prod.snd hx
    have hxGmem : x.1 ∈ (powMonoidHom n : G →* G).range :=
      (QuotientGroup.eq_one_iff x.1).1 hxG
    have hxHmem : x.2 ∈ (powMonoidHom n : H →* H).range :=
      (QuotientGroup.eq_one_iff x.2).1 hxH
    rw [MonoidHom.mem_range] at hxGmem hxHmem ⊢
    rcases hxGmem with ⟨g, hg⟩
    rcases hxHmem with ⟨h, hh⟩
    refine ⟨(g, h), ?_⟩
    ext
    · change g ^ n = x.1
      simpa only [powMonoidHom_apply] using hg
    · change h ^ n = x.2
      simpa only [powMonoidHom_apply] using hh
  · intro hx
    rw [MonoidHom.mem_ker]
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    apply Prod.ext
    · exact (QuotientGroup.eq_one_iff ((y.1) ^ n)).2
        ((MonoidHom.mem_range (G := G)).2 ⟨y.1, rfl⟩)
    · exact (QuotientGroup.eq_one_iff ((y.2) ^ n)).2
        ((MonoidHom.mem_range (G := H)).2 ⟨y.2, rfl⟩)

def nthPowerProductQuotientEquiv (n : ℕ) :
    (G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range ≃*
      (G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (nthPowerProductQuotientHom_ker G H n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (nthPowerProductQuotientHom G H n)
      (nthPowerProductQuotientHom_surjective G H n))

noncomputable instance finite_powMonoidHom_rangeQuotient_prod (n : ℕ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Finite ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) :=
  Finite.of_equiv
    ((G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range))
    (nthPowerProductQuotientEquiv G H n).symm.toEquiv

theorem cardinal_mk_nthPowerProductQuotient (n : ℕ) :
    Cardinal.mk ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) =
      Cardinal.mk
        ((G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range)) :=
  Cardinal.mk_congr (nthPowerProductQuotientEquiv G H n).toEquiv

theorem card_nthPowerProductQuotient (n : ℕ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Nat.card ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) =
      Nat.card (G ⧸ (powMonoidHom n : G →* G).range) *
        Nat.card (H ⧸ (powMonoidHom n : H →* H).range) := by
  rw [Nat.card_congr (nthPowerProductQuotientEquiv G H n).toEquiv,
    Nat.card_prod]

theorem card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)]
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (H ⧸ (powMonoidHom n : H →* H).range) *
        Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
  calc
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
        Nat.card ((H × U) ⧸ (powMonoidHom n : (H × U) →* (H × U)).range) := by
      rw [Nat.card_congr
        (nthPowerQuotientEquivOfMulEquiv G (H × U) n e).toEquiv]
    _ =
        Nat.card (H ⧸ (powMonoidHom n : H →* H).range) *
          Nat.card (U ⧸ (powMonoidHom n : U →* U).range) :=
      card_nthPowerProductQuotient H U n

theorem cardinal_mk_nthPowerQuotient_eq_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U) :
    Cardinal.lift.{max uH uU, uG}
        (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, max uH uU} (Cardinal.mk
        ((H ⧸ (powMonoidHom n : H →* H).range) × (U ⧸ (powMonoidHom n : U →* U).range))) :=
  Cardinal.mk_congr_lift
    ((nthPowerQuotientEquivOfMulEquiv G (H × U) n e).trans
      (nthPowerProductQuotientEquiv H U n)).toEquiv

theorem powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range =
      integerMultipleSubgroup (n : ℤ) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    rw [mem_integerMultipleSubgroup_iff, powMonoidHom_apply, Int.toAdd_pow]
    exact ⟨y.toAdd, by ring⟩
  · intro hx
    rw [mem_integerMultipleSubgroup_iff] at hx
    rcases hx with ⟨k, hk⟩
    rw [MonoidHom.mem_range]
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [powMonoidHom_apply, Int.toAdd_pow, toAdd_ofAdd, hk]
    ring

theorem finite_multiplicativeInt_nthPowerQuotient
    {n : ℕ} (hn : n ≠ 0) :
    Finite (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) := by
  rw [powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup]
  have hnabs : (n : ℤ).natAbs ≠ 0 := by simpa using hn
  let : NeZero (n : ℤ).natAbs := ⟨hnabs⟩
  exact Finite.of_equiv
    (Multiplicative (ZMod (n : ℤ).natAbs))
    (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ)).symm.toEquiv

theorem finite_nthPowerQuotient_of_mulEquiv_units_prod_int
    {n : ℕ} [NeZero n] (e : G ≃* U × Multiplicative ℤ)
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  let : Finite
      (Multiplicative ℤ ⧸
        (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) :=
    finite_multiplicativeInt_nthPowerQuotient (NeZero.ne n)
  exact finite_nthPowerQuotient_of_mulEquiv
    G (U × Multiplicative ℤ) n e

theorem cardinal_mk_multiplicativeInt_nthPowerQuotient (n : ℕ) :
    Cardinal.mk
        (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) =
      Cardinal.mk (Multiplicative (ZMod (n : ℤ).natAbs)) :=
  Cardinal.mk_congr
    ((QuotientGroup.quotientMulEquivOfEq
      (powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup n)).trans
        (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ))).toEquiv

theorem card_multiplicativeInt_nthPowerQuotient
    {n : ℕ} (hn : n ≠ 0)
    [Finite (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range)] :
    Nat.card
        (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) = n := by
  rw [Nat.card_congr
    ((QuotientGroup.quotientMulEquivOfEq
      (powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup n)).trans
        (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ))).toEquiv]
  rw [Nat.card_congr
    (Multiplicative.toAdd :
      Multiplicative (ZMod ((n : ℤ).natAbs)) ≃ ZMod ((n : ℤ).natAbs))]
  have hnabs : (n : ℤ).natAbs ≠ 0 := by simpa using hn
  let : NeZero (n : ℤ).natAbs := ⟨hnabs⟩
  have hcard : Nat.card (ZMod ((n : ℤ).natAbs)) = (n : ℤ).natAbs :=
    Nat.card_zmod ((n : ℤ).natAbs)
  simp at hcard ⊢

theorem powMonoidHom_ker_multiplicativeInt_eq_bot
    {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_bot]
    apply Multiplicative.toAdd.injective
    have hmul : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      have h := congrArg Multiplicative.toAdd hx
      simpa [Int.toAdd_pow] using h
    have hnZ : (n : ℤ) ≠ 0 := by
      exact_mod_cast hn
    exact (mul_eq_zero.mp hmul).resolve_left hnZ
  · intro hx
    rw [Subgroup.mem_bot] at hx
    rw [MonoidHom.mem_ker, hx, powMonoidHom_apply, one_pow]

theorem finite_multiplicativeInt_nthPowerKernel
    {n : ℕ} (hn : n ≠ 0) :
    Finite ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker) := by
  rw [powMonoidHom_ker_multiplicativeInt_eq_bot (n := n) hn]
  infer_instance

theorem card_multiplicativeInt_nthPowerKernel
    {n : ℕ} (hn : n ≠ 0)
    [Finite ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker)] :
    Nat.card ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker) = 1 := by
  rw [powMonoidHom_ker_multiplicativeInt_eq_bot (n := n) hn]
  simp

theorem card_nthPowerQuotient_eq_mul_of_mulEquiv_units_prod_int
    {n : ℕ} (hn : n ≠ 0) (e : G ≃* U × Multiplicative ℤ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n * Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
  let := finite_multiplicativeInt_nthPowerQuotient hn
  calc
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
        Nat.card ((U × Multiplicative ℤ) ⧸
          (powMonoidHom n : (U × Multiplicative ℤ) →* (U × Multiplicative ℤ)).range) := by
      rw [Nat.card_congr
        (nthPowerQuotientEquivOfMulEquiv G (U × Multiplicative ℤ) n e).toEquiv]
    _ =
        Nat.card (U ⧸ (powMonoidHom n : U →* U).range) *
          Nat.card (Multiplicative ℤ ⧸
            (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) :=
      card_nthPowerProductQuotient U (Multiplicative ℤ) n
    _ = Nat.card (U ⧸ (powMonoidHom n : U →* U).range) * n := by
      rw [card_multiplicativeInt_nthPowerQuotient hn]
    _ = n * Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
      rw [Nat.mul_comm]

theorem cardinal_mk_nthPowerQuotient_eq_of_mulEquiv_units_prod_int
    (n : ℕ) (e : G ≃* U × Multiplicative ℤ) :
    Cardinal.lift.{uU, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, uU} (Cardinal.mk
        ((U ⧸ (powMonoidHom n : U →* U).range) ×
          (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range))) :=
  Cardinal.mk_congr_lift
    ((nthPowerQuotientEquivOfMulEquiv G (U × Multiplicative ℤ) n e).trans
      (nthPowerProductQuotientEquiv U (Multiplicative ℤ) n)).toEquiv

theorem card_nthPowerKernel_eq_of_mulEquiv_units_prod_int
    {n : ℕ} (hn : n ≠ 0) (e : G ≃* U × Multiplicative ℤ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : U →* U).ker)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card ((powMonoidHom n : U →* U).ker) := by
  let := finite_multiplicativeInt_nthPowerKernel hn
  rw [card_nthPowerKernel_eq_mul_of_mulEquiv_prod
    G U (Multiplicative ℤ) n e]
  rw [card_multiplicativeInt_nthPowerKernel hn, Nat.mul_one]

theorem cardinal_mk_nthPowerKernel_eq_of_mulEquiv_units_prod_int
    (n : ℕ) (e : G ≃* U × Multiplicative ℤ) :
    Cardinal.lift.{uU, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uU} (Cardinal.mk
        ((powMonoidHom n : U →* U).ker ×
          (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker)) :=
  Cardinal.mk_congr_lift
    ((nthPowerKernelEquivOfMulEquiv G (U × Multiplicative ℤ) n e).trans
      (nthPowerKernelProductEquiv U (Multiplicative ℤ) n)).toEquiv

end NthPowers

section AdditivePowers

universe uA uB uG

variable (A : Type uA) [AddCommGroup A]

abbrev nsmulAddHom (n : ℕ) : A →+ A :=
  nsmulAddMonoidHom n

abbrev nsmulAddSubgroup (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).range

abbrev nsmulAddKernel (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).ker

@[simp]
theorem mem_nsmulAddSubgroup_iff {n : ℕ} {x : A} :
    x ∈ nsmulAddSubgroup A n ↔ ∃ y : A, n • y = x := by
  simp [nsmulAddSubgroup, AddMonoidHom.mem_range]

@[simp]
theorem mem_nsmulAddKernel_iff {n : ℕ} {x : A} :
    x ∈ nsmulAddKernel A n ↔ n • x = 0 := by
  simp [nsmulAddKernel, AddMonoidHom.mem_ker]

theorem powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range =
      AddSubgroup.toSubgroup (nsmulAddSubgroup A n) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    simp
  · intro hx
    rw [MonoidHom.mem_range]
    have hxadd : Multiplicative.toAdd x ∈ nsmulAddSubgroup A n := by
      simpa using hx
    rw [mem_nsmulAddSubgroup_iff] at hxadd
    rcases hxadd with ⟨y, hy⟩
    refine ⟨Multiplicative.ofAdd y, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [hy]

theorem cardinal_mk_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
    (n : ℕ) :
    Cardinal.mk
        (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      Cardinal.mk (A ⧸ nsmulAddSubgroup A n) := by
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  rfl

def multiplicativeNthPowerQuotientEquivAdditive (n : ℕ) :
    (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) ≃
      (A ⧸ nsmulAddSubgroup A n) := by
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  exact Equiv.refl _

noncomputable instance finite_multiplicative_nthPowerQuotient
    (n : ℕ) [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Finite
      (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) :=
  Finite.of_equiv (A ⧸ nsmulAddSubgroup A n)
    (multiplicativeNthPowerQuotientEquivAdditive A n).symm

theorem card_multiplicative_nthPowerQuotient_eq_nsmulAddSubgroup_index
    (n : ℕ)
    [Finite (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)] :
    Nat.card (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      (nsmulAddSubgroup A n).index := by
  rw [← Subgroup.index_eq_card
    (H := (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)]
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  simp

theorem card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
    (n : ℕ)
    [Finite (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)]
    [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Nat.card (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      Nat.card (A ⧸ nsmulAddSubgroup A n) := by
  rw [card_multiplicative_nthPowerQuotient_eq_nsmulAddSubgroup_index]
  rw [AddSubgroup.index_eq_card]

theorem powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker =
      AddSubgroup.toSubgroup (nsmulAddKernel A n) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    change Multiplicative.toAdd x ∈ nsmulAddKernel A n
    rw [mem_nsmulAddKernel_iff]
    have h := congrArg Multiplicative.toAdd hx
    simpa using h
  · intro hx
    have hxadd : Multiplicative.toAdd x ∈ nsmulAddKernel A n := by
      simpa using hx
    rw [mem_nsmulAddKernel_iff] at hxadd
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    simpa using hxadd

theorem cardinal_mk_multiplicative_nthPowerKernel_eq_nsmulAddKernel
    (n : ℕ) :
    Cardinal.mk ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) =
      Cardinal.mk (nsmulAddKernel A n) := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  rfl

def multiplicativeNthPowerKernelEquivAdditive (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker ≃ nsmulAddKernel A n := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  exact Equiv.refl _

noncomputable instance finite_multiplicative_nthPowerKernel
    (n : ℕ) [Finite (nsmulAddKernel A n)] :
    Finite ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) :=
  Finite.of_equiv (nsmulAddKernel A n)
    (multiplicativeNthPowerKernelEquivAdditive A n).symm

section AdditiveProducts

variable (B : Type uB) [AddCommGroup B]

noncomputable instance finite_nsmulAddQuotient_prod (n : ℕ)
    [Finite (A ⧸ nsmulAddSubgroup A n)]
    [Finite (B ⧸ nsmulAddSubgroup B n)] :
    Finite ((A × B) ⧸ nsmulAddSubgroup (A × B) n) := by
  let e := MulEquiv.prodMultiplicative A B
  let : Finite
      (Multiplicative (A × B) ⧸
        (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range) :=
    finite_nthPowerQuotient_of_mulEquiv
      (Multiplicative (A × B))
      (Multiplicative A × Multiplicative B) n e
  exact Finite.of_equiv
    (Multiplicative (A × B) ⧸
      (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range)
    (multiplicativeNthPowerQuotientEquivAdditive (A × B) n)

noncomputable instance finite_nsmulAddKernel_prod (n : ℕ)
    [Finite (nsmulAddKernel A n)]
    [Finite (nsmulAddKernel B n)] :
    Finite (nsmulAddKernel (A × B) n) := by
  let e := MulEquiv.prodMultiplicative A B
  let : Finite
      ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker) :=
    Finite.of_equiv
      ((powMonoidHom n : (Multiplicative A × Multiplicative B) →* (Multiplicative A × Multiplicative B)).ker)
      (nthPowerKernelEquivOfMulEquiv
        (Multiplicative (A × B))
        (Multiplicative A × Multiplicative B) n e).symm.toEquiv
  exact Finite.of_equiv
    ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker)
    (multiplicativeNthPowerKernelEquivAdditive (A × B) n)

end AdditiveProducts

theorem card_multiplicative_nthPowerKernel_eq_nsmulAddKernel
    (n : ℕ)
    [Finite ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker)]
    [Finite (nsmulAddKernel A n)] :
    Nat.card ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) =
      Nat.card (nsmulAddKernel A n) := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  rfl

theorem card_additive_nsmulQuotient_eq_nsmulKernel
    [Finite A] (n : ℕ) :
    Nat.card (A ⧸ nsmulAddSubgroup A n) =
      Nat.card (nsmulAddKernel A n) := by
  rw [← card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n]
  rw [card_nthPowerQuotient_eq_nthPowerKernel
    (Multiplicative A) n]
  exact card_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n

variable (G : Type uG) [CommGroup G]

theorem cardinal_mk_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    Cardinal.lift.{uA, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, uA} (Cardinal.mk (A ⧸ nsmulAddSubgroup A n)) := by
  calc
    Cardinal.lift.{uA, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
        Cardinal.lift.{uG, uA}
          (Cardinal.mk (Multiplicative A ⧸
            (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)) :=
      Cardinal.mk_congr_lift
        (nthPowerQuotientEquivOfMulEquiv G (Multiplicative A) n e).toEquiv
    _ = Cardinal.lift.{uG, uA}
        (Cardinal.mk (A ⧸ nsmulAddSubgroup A n)) :=
      congrArg Cardinal.lift
        (cardinal_mk_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n)

theorem card_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (A ⧸ nsmulAddSubgroup A n) := by
  rw [Nat.card_congr
    (nthPowerQuotientEquivOfMulEquiv G (Multiplicative A) n e).toEquiv]
  exact card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n

theorem card_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite (nsmulAddKernel A n)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card (nsmulAddKernel A n) := by
  rw [Nat.card_congr
    (nthPowerKernelEquivOfMulEquiv G (Multiplicative A) n e).toEquiv]
  exact card_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n

theorem cardinal_mk_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    Cardinal.lift.{uA, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uA} (Cardinal.mk (nsmulAddKernel A n)) := by
  calc
    Cardinal.lift.{uA, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uA}
        (Cardinal.mk ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker)) :=
      Cardinal.mk_congr_lift
        (nthPowerKernelEquivOfMulEquiv G (Multiplicative A) n e).toEquiv
    _ = Cardinal.lift.{uG, uA} (Cardinal.mk (nsmulAddKernel A n)) :=
      congrArg Cardinal.lift
        (cardinal_mk_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n)

theorem powMonoidHom_range_eq_comap_nsmulAddSubgroup_toSubgroup_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    (powMonoidHom n : G →* G).range =
      (AddSubgroup.toSubgroup (nsmulAddSubgroup A n)).comap e.toMonoidHom := by
  ext x
  constructor
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddSubgroup A n)
    have hxpow : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range := by
      rw [MonoidHom.mem_range] at hx ⊢
      rcases hx with ⟨y, hy⟩
      refine ⟨e y, ?_⟩
      rw [← hy]
      simp only [powMonoidHom_apply, map_pow]
    simpa [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
      (A := A) n] using hxpow
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddSubgroup A n) at hx
    have hxpow : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range := by
      simpa [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
        (A := A) n] using hx
    rw [MonoidHom.mem_range] at hxpow
    rcases hxpow with ⟨y, hy⟩
    rw [MonoidHom.mem_range]
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [powMonoidHom_apply] at hy
    rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, hy]

theorem powMonoidHom_ker_eq_comap_nsmulAddKernel_toSubgroup_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    (powMonoidHom n : G →* G).ker =
      (AddSubgroup.toSubgroup (nsmulAddKernel A n)).comap e.toMonoidHom := by
  ext x
  constructor
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddKernel A n)
    have hxker : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker := by
      exact (MonoidHom.mem_ker
        (G := Multiplicative A)).2 (by
        have hxpow : x ^ n = 1 :=
          (MonoidHom.mem_ker (G := G)).1 hx
        change (e x) ^ n = 1
        simpa [map_pow] using congrArg e hxpow)
    simpa [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
      (A := A) n] using hxker
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddKernel A n) at hx
    have hxker : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker := by
      simpa [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
        (A := A) n] using hx
    rw [MonoidHom.mem_ker] at hxker ⊢
    apply e.injective
    simpa [map_pow] using hxker

theorem powMonoidHom_range_eq_comap_toSubgroup_of_nsmulAddSubgroup_eq
    (n : ℕ) (e : G ≃* Multiplicative A) (B : AddSubgroup A)
    (hB : nsmulAddSubgroup A n = B) :
    (powMonoidHom n : G →* G).range =
      (AddSubgroup.toSubgroup B).comap e.toMonoidHom := by
  rw [← hB]
  exact powMonoidHom_range_eq_comap_nsmulAddSubgroup_toSubgroup_of_mulEquiv
    (A := A) (G := G) n e

theorem powMonoidHom_ker_eq_comap_toSubgroup_of_nsmulAddKernel_eq
    (n : ℕ) (e : G ≃* Multiplicative A) (B : AddSubgroup A)
    (hB : nsmulAddKernel A n = B) :
    (powMonoidHom n : G →* G).ker =
      (AddSubgroup.toSubgroup B).comap e.toMonoidHom := by
  rw [← hB]
  exact powMonoidHom_ker_eq_comap_nsmulAddKernel_toSubgroup_of_mulEquiv
    (A := A) (G := G) n e

end AdditivePowers

end LocalFieldTheory

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.LocalBlocks
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory
open AlgebraicNumberTheory.Valuations
open CyclicCohomology
open HilbertRamification

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def chosenInfinitePlaceAbove
    (v : InfinitePlace K) : InfinitePlace L :=
  Classical.choose
    (InfinitePlace.comap_surjective (K := L) v)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem chosenInfinitePlaceAbove_comap
    (v : InfinitePlace K) :
    (chosenInfinitePlaceAbove (L := L) v).comap
        (algebraMap K L) = v :=
  Classical.choose_spec
    (InfinitePlace.comap_surjective (K := L) v)

abbrev RelativeUnrestrictedSPlaceIndex
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  Sum (InfinitePlace K)
    {v : HeightOneSpectrum (𝓞 K) // v ∈ S}

noncomputable def relativeUnrestrictedSPlaceDatum
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeUnrestrictedSPlaceIndex (K := K) S →
      LocalPlaceDatum K L
  | Sum.inl v =>
      { base := v.1
        base_isNontrivial := v.isNontrivial
        extension :=
          infinitePlaceAbsoluteValueExtension
            v (chosenInfinitePlaceAbove (L := L) v)
            (chosenInfinitePlaceAbove_comap
              (L := L) v) }
  | Sum.inr v =>
      { base := HeightOneSpectrum.adicAbv K v.1
        base_isNontrivial :=
          RayClass.adicAbv_isNontrivial v.1
        extension :=
          chosenFinitePlaceExtension
            (L := L) v.1 }

abbrev RelativeUnrestrictedSPlaceFactor
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeUnrestrictedSPlaceIndex (K := K) S → Type
  | Sum.inl v => (v.Completion ⊗[K] L)ˣ
  | Sum.inr v => (v.1.adicCompletion K ⊗[K] L)ˣ

noncomputable instance relativeUnrestrictedSPlaceFactorCommGroup
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : RelativeUnrestrictedSPlaceIndex (K := K) S) :
    CommGroup
      (RelativeUnrestrictedSPlaceFactor
        (K := K) (L := L) S i) := by
  cases i <;> infer_instance

abbrev RelativeUnrestrictedSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ i : RelativeUnrestrictedSPlaceIndex (K := K) S,
    RelativeUnrestrictedSPlaceFactor
      (K := K) (L := L) S i

noncomputable abbrev relativeUnrestrictedSPlaceFactorsAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeUnrestrictedSPlaceFactors
        (K := K) (L := L) S) := by
  letI : ∀ i :
      RelativeUnrestrictedSPlaceIndex (K := K) S,
      MulDistribMulAction (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactor
          (K := K) (L := L) S i) :=
    fun i => by
      cases i with
      | inl v =>
          exact
            scalarTensorUnitsAction
              (K := K) (L := L)
              (A := v.Completion)
      | inr v =>
          exact
            scalarTensorUnitsAction
              (K := K) (L := L)
              (A := v.1.adicCompletion K)
  exact
    piMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeUnrestrictedSPlaceFactor
        (K := K) (L := L) S)

set_option maxHeartbeats 1000000 in
noncomputable def
    relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeUnrestrictedSPlaceFactors
        (K := K) (L := L) S ≃*
      LocalBlockFamily
        (relativeUnrestrictedSPlaceDatum
          (K := K) (L := L) S) :=
  MulEquiv.piCongrRight fun i => by
    cases i with
    | inl v =>
        exact
          infinitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) v v.isNontrivial
            (infinitePlaceAbsoluteValueExtension
              v (chosenInfinitePlaceAbove (L := L) v)
              (chosenInfinitePlaceAbove_comap
                (L := L) v))
    | inr v =>
        exact
          finitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) v.1
            (chosenFinitePlaceExtension
              (L := L) v.1)

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem
    relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (z : RelativeUnrestrictedSPlaceFactors
      (K := K) (L := L) S) :
    relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily
        (K := K) (L := L) S
        ((relativeUnrestrictedSPlaceFactorsAction
          (K := K) (L := L) S).smul σ z) =
      (localBlockFamilyAction
          (relativeUnrestrictedSPlaceDatum
            (K := K) (L := L) S)).smul σ
        (relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily
          (K := K) (L := L) S z) := by
  funext i
  cases i with
  | inl v =>
      let u :=
        infinitePlaceAbsoluteValueExtension
          v (chosenInfinitePlaceAbove (L := L) v)
          (chosenInfinitePlaceAbove_comap (L := L) v)
      let :=
        scalarTensorUnitsAction
          (K := K) (L := L) (A := v.Completion)
      let :=
        decompositionGroupLocalUnitsAction
          v.1 v.isNontrivial u
      let : MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock v.1 v.isNontrivial u) :=
        inducedMulDistribMulAction
          (absoluteValueDecompositionGroup K u.1)
      change
        infinitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) v v.isNontrivial u
            (σ • z (Sum.inl v)) =
          σ •
            infinitePlaceTensorUnitsEquivLocalPlaceBlock
              (K := K) (L := L) v v.isNontrivial u
              (z (Sum.inl v))
      exact
        infinitePlaceTensorUnitsEquivLocalPlaceBlock_smul
          (K := K) (L := L) v v.isNontrivial u
          σ (z (Sum.inl v))
  | inr v =>
      let u := chosenFinitePlaceExtension (L := L) v.1
      let :=
        scalarTensorUnitsAction
          (K := K) (L := L) (A := v.1.adicCompletion K)
      let :=
        decompositionGroupLocalUnitsAction
          (HeightOneSpectrum.adicAbv K v.1)
          (RayClass.adicAbv_isNontrivial v.1) u
      let : MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (HeightOneSpectrum.adicAbv K v.1)
            (RayClass.adicAbv_isNontrivial v.1) u) :=
        inducedMulDistribMulAction
          (absoluteValueDecompositionGroup K u.1)
      change
        finitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) v.1 u
            (σ • z (Sum.inr v)) =
          σ •
            finitePlaceTensorUnitsEquivLocalPlaceBlock
              (K := K) (L := L) v.1 u
              (z (Sum.inr v))
      exact
        finitePlaceTensorUnitsEquivLocalPlaceBlock_smul
          (K := K) (L := L) v.1 u
          σ (z (Sum.inr v))

noncomputable def relativeUnrestrictedSPlaceFactorsEquivProd
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeUnrestrictedSPlaceFactors
        (K := K) (L := L) S ≃*
      (∀ v : InfinitePlace K,
          (v.Completion ⊗[K] L)ˣ) ×
        (∀ v :
          {v : HeightOneSpectrum (𝓞 K) // v ∈ S},
          (v.1.adicCompletion K ⊗[K] L)ˣ) where
  toFun z :=
    ⟨fun v => z (Sum.inl v),
      fun v => z (Sum.inr v)⟩
  invFun z
    | Sum.inl v => z.1 v
    | Sum.inr v => z.2 v
  left_inv z := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityPrimeNorm
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

variable (i : L →ₐ[K] SeparableClosure K)


local instance concretePrimeNormBaseNormal :
    (extensionSubgroup (intrinsicFiniteAbstractBase K).field
      ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below).Normal := ((finiteGaloisAbstractExtensionOfEmbedding K L i)).normal

local instance concretePrimeNormIntrinsicNormal :
    (extensionSubgroup (intrinsicAbstractBase K)
      ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below).Normal := ((finiteGaloisAbstractExtensionOfEmbedding K L i)).normal

local instance concretePrimeNormExtensionNormal (D : DegreeData (intrinsicAbsoluteGalois K)) :
    (extensionSubgroup ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D).field
      ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below).Normal := ((finiteGaloisAbstractExtensionOfEmbedding K L i)).normal

theorem concreteNormResidueSymbolOfEmbedding_apply_primeNorm
    (D : DegreeData (intrinsicAbsoluteGalois K)) (v : ValuationData D (intrinsicAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (intrinsicAbsoluteUnits K))
    (q : ((finiteGaloisAbstractExtensionOfEmbedding K L i)).extensionQuotient)
    (sigma : D.FrobeniusElements
      ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below)
    (hsigma : D.frobeniusRestriction
      ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma = q)
    (pi : ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
      (D.frobeniusFixedField ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D)
        ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma))
    (hpi :
      letI : Finite ((intrinsicFiniteAbstractBase K).field.toSubgroup ⧸
          extensionSubgroup (intrinsicFiniteAbstractBase K).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below) := by
        change Finite ((intrinsicAbstractBase K).toSubgroup ⧸
          extensionSubgroup (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below)
        exact ((finiteGaloisAbstractExtensionOfEmbedding K L i)).finite
      let KR := (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D
      let S := D.frobeniusFixedField KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
      letI : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
          extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) S (le_baseField S)) :=
        D.frobeniusFixedField_absoluteFinite
          (intrinsicFiniteAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
      let Sigma : FiniteAbstractField (intrinsicAbsoluteGalois K) := ⟨S, inferInstance⟩
      v.IsPrimeElement Sigma pi)
    (x : Kˣ)
    (hx :
      let KR := (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D
      let S := D.frobeniusFixedField KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
      let hSB := D.frobeniusFixedField_le KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
      letI : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
          extensionSubgroup (intrinsicAbstractBase K) S hSB) :=
        D.frobeniusFixedField_finite
          KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x) =
        relativeNorm
          (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) S hSB pi) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf x =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q) := by
  dsimp only at hx
  let BK := intrinsicFiniteAbstractBase K
  let hEfinite : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below) :=
    ((finiteGaloisAbstractExtensionOfEmbedding K L i)).finite
  let hBKEfinite : Finite (BK.field.toSubgroup ⧸
      extensionSubgroup BK.field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below) := by
    change Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below)
    exact hEfinite
  let KR := BK.toFiniteResidueAbstractField D
  let S := D.frobeniusFixedField KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
  let hSB := D.frobeniusFixedField_le
    KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
  let hSBfinite : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) S hSB) :=
    D.frobeniusFixedField_finite
      KR ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below sigma
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let a := relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) S hSB pi
  have hbase : e (Additive.ofMul x) = a := by
    simpa only [BK, KR, S, hSB, e, a] using hx
  have hprimeNorm :
      D.finiteReciprocityHom (intrinsicAbsoluteUnits K) v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
          BK ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below (Additive.ofMul q) =
        finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below a := by
    simpa only [BK, KR, S, hSB, a] using
      D.finiteReciprocityHom_apply_eq_primeNormClass
        (intrinsicAbsoluteUnits K) v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
        BK ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below
        (Additive.ofMul q) sigma hsigma pi hpi
  have hreciprocity :
      D.abstractReciprocityEquiv (intrinsicAbsoluteUnits K) v hcf BK (finiteGaloisAbstractExtensionOfEmbedding K L i)
          (Additive.ofMul (Group.Abelianization.of q)) =
        finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below a := by
    rw [D.abstractReciprocityEquiv_apply_of (intrinsicAbsoluteUnits K) v hcf BK (finiteGaloisAbstractExtensionOfEmbedding K L i) q]
    exact hprimeNorm
  have hnormTransport :
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) ((finiteGaloisAbstractExtensionOfEmbedding K L i)).field ((finiteGaloisAbstractExtensionOfEmbedding K L i)).below a) =
        Additive.ofMul (normClass K L x) := by
    rw [← hbase]
    convert
      finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
        K L i x using 1 <;>
      rfl
  have hsource :
      MulEquiv.toAdditive
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L i).abelianizationCongr.symm)
          (Additive.ofMul (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q))) =
        Additive.ofMul (Group.Abelianization.of q) := by
    change
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L i).abelianizationCongr.symm
          (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)) =
        Group.Abelianization.of q
    rw [← abelianizationCongr_of
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i) q]
    exact
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K L i).abelianizationCongr.symm_apply_apply _
  have hforward :
      concreteReciprocityAddEquivOfEmbedding K L i D v hcf
          (Additive.ofMul (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q))) =
        Additive.ofMul (normClass K L x) := by
    change
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (D.abstractReciprocityEquiv (intrinsicAbsoluteUnits K) v hcf BK (finiteGaloisAbstractExtensionOfEmbedding K L i)
            (MulEquiv.toAdditive
              ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                K L i).abelianizationCongr.symm)
              (Additive.ofMul (Group.Abelianization.of
                (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                  K L i q))))) =
        Additive.ofMul (normClass K L x)
    rw [hsource, hreciprocity, hnormTransport]
  change
    (concreteReciprocityEquivOfEmbedding K L i D v hcf).symm
        (normClass K L x) =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)
  apply (concreteReciprocityEquivOfEmbedding K L i D v hcf).injective
  rw [(concreteReciprocityEquivOfEmbedding K L i D v hcf).apply_symm_apply]
  exact (congrArg Additive.toMul hforward).symm

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Reassociation
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

abbrev RelativeOutsideSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
    relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w.1

noncomputable abbrev relativeOutsideSPlaceFactorsAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeOutsideSPlaceFactors
        (K := K) (L := L) S) := by
  letI : ∀ w :
      {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
      MulDistribMulAction (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w.1) :=
    fun w =>
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w.1
  exact
    piMulDistribMulAction
      (L ≃ₐ[K] L)
      (fun w :
        {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
          relativeLocalTensorDecompositionIntegralUnitSubgroup
            (K := K) (L := L) w.1)

noncomputable abbrev relativeUnrestrictedProdOutsideAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S ×
        RelativeOutsideSPlaceFactors
          (K := K) (L := L) S) := by
  letI :=
    relativeUnrestrictedSPlaceFactorsAction
      (K := K) (L := L) S
  letI :=
    relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
  infer_instance

noncomputable def
    relativeIdeleSPlaceFactorsEquivUnrestrictedProdOutside
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeIdeleSPlaceFactors (K := K) (L := L) S ≃*
      RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S ×
        RelativeOutsideSPlaceFactors
          (K := K) (L := L) S where
  toFun z :=
    ⟨fun i =>
      match i with
      | Sum.inl w => z.1 w
      | Sum.inr w => z.2.1 w,
      z.2.2⟩
  invFun z :=
    ⟨fun w => z.1 (Sum.inl w),
      ⟨fun w => z.1 (Sum.inr w), z.2⟩⟩
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · rfl
  map_mul' x y := by
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · rfl

omit [NumberField L] [IsGalois K L] in

theorem
    relativeIdeleSPlaceFactorsEquivUnrestrictedProdOutside_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleSPlaceFactors
      (K := K) (L := L) S) :
    relativeIdeleSPlaceFactorsEquivUnrestrictedProdOutside
        (K := K) (L := L) S
        ((relativeIdeleSPlaceFactorsAction
          (K := K) (L := L) S).smul σ z) =
      (relativeUnrestrictedProdOutsideAction
        (K := K) (L := L) S).smul σ
        (relativeIdeleSPlaceFactorsEquivUnrestrictedProdOutside
          (K := K) (L := L) S z) := by
  apply Prod.ext
  · funext i
    cases i <;> rfl
  · rfl

noncomputable def
    relativeIdeleSupportedEquivUnrestrictedProdOutside
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S ≃*
      RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S ×
        RelativeOutsideSPlaceFactors
          (K := K) (L := L) S :=
  (relativeIdeleSupportedEquivSPlaceFactors
      (K := K) (L := L) S).trans
    (relativeIdeleSPlaceFactorsEquivUnrestrictedProdOutside
      (K := K) (L := L) S)

omit [IsGalois K L] in

theorem
    relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S) :
    relativeIdeleSupportedEquivUnrestrictedProdOutside
        (K := K) (L := L) S
        ((relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
          (K := K) (L := L) S).smul σ z) =
      (relativeUnrestrictedProdOutsideAction
        (K := K) (L := L) S).smul σ
        (relativeIdeleSupportedEquivUnrestrictedProdOutside
          (K := K) (L := L) S z) := by
  apply Prod.ext
  · funext i
    cases i with
    | inl w =>
        let :=
          scalarTensorUnitsAction
            (K := K) (L := L) (A := w.Completion)
        exact
          RelativeIdeleGroup.infiniteComponent_smul
            (K := K) (L := L) w σ z
    | inr w =>
        let :=
          scalarTensorUnitsAction
            (K := K) (L := L)
            (A := w.1.adicCompletion K)
        exact
          RelativeIdeleGroup.finiteComponent_smul
            (K := K) (L := L) w.1 σ z
  · funext w
    apply Subtype.ext
    let :=
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := w.1.adicCompletion K)
    exact
      RelativeIdeleGroup.finiteComponent_smul
        (K := K) (L := L) w.1 σ z

noncomputable def
    relativeIdeleSupportedHerbrandH0EquivUnrestrictedProdOutside
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    letI :=
      relativeUnrestrictedProdOutsideAction
        (K := K) (L := L) S
    HerbrandH0 (L ≃ₐ[K] L)
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) ≃*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S ×
          RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) := by
  letI :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  letI :=
    relativeUnrestrictedProdOutsideAction
      (K := K) (L := L) S
  exact
    herbrandH0EquivariantMulEquiv
      (relativeIdeleSupportedEquivUnrestrictedProdOutside
        (K := K) (L := L) S)
      (relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
        (K := K) (L := L) S)

noncomputable def
    relativeIdeleSupportedHerbrandHMinusOneEquivUnrestrictedProdOutside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    letI :=
      relativeUnrestrictedProdOutsideAction
        (K := K) (L := L) S
    HerbrandHMinusOne (L ≃ₐ[K] L)
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) σ ≃*
      HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S ×
          RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) σ := by
  letI :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  letI :=
    relativeUnrestrictedProdOutsideAction
      (K := K) (L := L) S
  exact
    herbrandHMinusOneEquivariantMulEquiv
      (relativeIdeleSupportedEquivUnrestrictedProdOutside
        (K := K) (L := L) S)
      (relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
        (K := K) (L := L) S) σ
end
end

