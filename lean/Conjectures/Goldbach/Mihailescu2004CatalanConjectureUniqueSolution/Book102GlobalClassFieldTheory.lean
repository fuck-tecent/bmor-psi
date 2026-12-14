import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book098GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book099GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book101GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicPrincipalAwayProduct
section
open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open Function

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

local instance (m : ℕ+) : NeZero (m : ℕ) :=
  ⟨m.ne_zero⟩

local instance rationalCyclotomicPrincipalPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalPrimePowerFiniteDimensional
    (p : Nat.Primes) (k : ℕ) :
    FiniteDimensional ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalPrimePowerIsGalois
    (p : Nat.Primes) (k : ℕ) :
    IsGalois ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_isGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
    IsAbelianGalois ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  IsAbelianGalois.of_algHom
    (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩).val

noncomputable local instance
    rationalCyclotomicPrincipalLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional m

noncomputable local instance
    rationalCyclotomicPrincipalLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois m

public noncomputable def rationalCyclotomicPrincipalHeightOneArtinInput
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩ ≃ₐ[ℚ]
      KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩ :=
  chosenFinitePlaceArtinMonoidHom
    (K := ℚ)
    (L :=
      KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
    v
    (IdeleGroup.finiteComponent v
      (IdeleGroup.principalIdele ℚ x))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem rationalCyclotomicPrincipalHeightOneArtinInput_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicPrincipalHeightOneArtinInput p k x v =
      chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L :=
          KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        v
        (IdeleGroup.finiteComponent v
          (IdeleGroup.principalIdele ℚ x)) := by
  rfl

public noncomputable def rationalCyclotomicPrincipalHeightOneCharacter
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (ZMod (p.1 ^ k))ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod
    (p.1 ^ k)
    (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
    (hK :=
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
    (rationalCyclotomicPrincipalHeightOneArtinInput p k x v)

theorem rationalCyclotomicPrincipalHeightOneCharacter_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicPrincipalHeightOneCharacter p k x v =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.principalIdele ℚ x))) := by
  rw [rationalCyclotomicPrincipalHeightOneCharacter,
    rationalCyclotomicPrincipalHeightOneArtinInput_spec]

noncomputable def rationalCyclotomicPrincipalFinitePlaceCharacter
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    (ZMod (p.1 ^ k))ˣ :=
  rationalCyclotomicPrincipalHeightOneCharacter p k x
    ((Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ)).symm q)

private theorem rationalCyclotomicPrincipalFinitePlaceCharacter_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      rationalCyclotomicPrincipalHeightOneCharacter p k x
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q) := by
  rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in

theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_chosenArtin_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)).symm q)
          (IdeleGroup.finiteComponent
            ((Rat.HeightOneSpectrum.primesEquiv
              (R := 𝓞 ℚ)).symm q)
            (IdeleGroup.principalIdele ℚ x))) := by
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_spec]
  exact
    rationalCyclotomicPrincipalHeightOneCharacter_spec p k x
      ((Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm q)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in

theorem rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime_succ_formula
    (p : Nat.Primes) (n : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p (n + 1) x p =
      Units.map
        (PadicInt.toZModPow (p := p.1) (n + 1)).toMonoidHom
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) := by
  have hwChosen :
      chosenFinitePlaceExtension
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)).symm p) =
        rationalCyclotomicChosenFinitePlaceExtension
          ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)).symm p) := rfl
  let localArtin : Gal(KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩ / ℚ) :=
    finitePlaceLocalToGlobalMonoidHom
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
      (rationalCyclotomicChosenFinitePlaceExtension
        ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p))
      (finitePlaceLocalArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        (rationalCyclotomicChosenFinitePlaceExtension
          ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p))
        (IdeleGroup.finiteComponent
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
          (IdeleGroup.principalIdele ℚ x)))
  let chosenArtin : Gal(KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩ / ℚ) :=
    chosenFinitePlaceArtinMonoidHom
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
      (IdeleGroup.finiteComponent
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        (IdeleGroup.principalIdele ℚ x))
  have hSpec :
      rationalCyclotomicPrincipalHeightOneArtinInput
          p (n + 1) x
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)).symm p) =
        chosenArtin := by
    dsimp only [chosenArtin]
    exact rationalCyclotomicPrincipalHeightOneArtinInput_spec
      p (n + 1) x
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
  have hFactor : chosenArtin = localArtin := by
    dsimp only [chosenArtin, localArtin]
    exact chosenFinitePlaceArtinMonoidHom_apply_factor_of_extension_eq
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
      (rationalCyclotomicChosenFinitePlaceExtension
        ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p))
      hwChosen
      (IdeleGroup.finiteComponent
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        (IdeleGroup.principalIdele ℚ x))
  have hLocal :
      localArtin = rationalCyclotomicPrincipalPrimeChosenArtin p n x := by
    dsimp only [localArtin]
    simp only [rationalCyclotomicPrincipalPrimeChosenArtin,
      rationalCyclotomicPrincipalPrimeModulus, RayClass.rationalPrime]
    rfl
  have hInput := hSpec.trans (hFactor.trans hLocal)
  have hCharacter := congrArg
    (fun sigma : Gal(
        KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩ / ℚ) =>
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ (n + 1))
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ (n + 1), pow_pos p.2.pos (n + 1)⟩)
        sigma)
    hInput
  calc
    rationalCyclotomicPrincipalFinitePlaceCharacter p (n + 1) x p = _ := by
      rw [rationalCyclotomicPrincipalFinitePlaceCharacter_spec,
        rationalCyclotomicPrincipalHeightOneCharacter]
    _ = _ := hCharacter
    _ = Units.map
        (PadicInt.toZModPow (p := p.1) (n + 1)).toMonoidHom
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) :=
      galEquivZMod_chosenFinitePlaceArtinMonoidHom_principal_at_prime p n x

theorem rationalPrime_not_dvd_pow_of_ne
    (q p : Nat.Primes) (hqp : q ≠ p) (k : ℕ) :
    ¬ q.1 ∣ p.1 ^ k := by
  intro hdiv
  apply hqp
  apply Subtype.ext
  exact Nat.prime_eq_prime_of_dvd_pow q.2 p.2 hdiv

theorem rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
    (p q : Nat.Primes) (hqp : q ≠ p)
    (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      (ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr
          (rationalPrime_not_dvd_pow_of_ne q p hqp k))) ^
        (-padicValRat q.1 (x : ℚ)) := by
  have hprime :
      RayClass.rationalPrime q =
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q) := by
    change
      (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q =
        (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q
    rfl
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_spec,
    rationalCyclotomicPrincipalHeightOneCharacter_spec, ← hprime]
  exact
    galEquivZMod_chosenFinitePlaceArtinMonoidHom_principal_of_not_dvd
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩ q
      (rationalPrime_not_dvd_pow_of_ne q p hqp k) x

theorem
    padicValRat_eq_zero_of_not_mem_rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p q : Nat.Primes)
    (hq :
      q ∉ rationalPrimeFactorizationPrimeSupport x p) :
    padicValRat q.1 (x : ℚ) = 0 := by
  have hqNat :
      q.1 ∉ rationalPrimeFactorizationSupport x p := by
    intro hmem
    exact hq
      ((mem_rationalPrimeFactorizationPrimeSupport_iff
        x p q).2 hmem)
  have hqNotLt :
      ¬ q.1 <
        max (max (x : ℚ).num.natAbs (x : ℚ).den) p.1 + 1 := by
    intro hlt
    apply hqNat
    rw [rationalPrimeFactorizationSupport,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, q.2⟩
  have hbound :
      max (max (x : ℚ).num.natAbs (x : ℚ).den) p.1 + 1 ≤
        q.1 :=
    Nat.le_of_not_gt hqNotLt
  have hnumLt :
      (x : ℚ).num.natAbs < q.1 := by
    apply lt_of_lt_of_le _ hbound
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_left (x : ℚ).num.natAbs (x : ℚ).den)
          (le_max_left
            (max (x : ℚ).num.natAbs (x : ℚ).den) p.1))
  have hdenLt :
      (x : ℚ).den < q.1 := by
    apply lt_of_lt_of_le _ hbound
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_right (x : ℚ).num.natAbs (x : ℚ).den)
          (le_max_left
            (max (x : ℚ).num.natAbs (x : ℚ).den) p.1))
  have hnumPos :
      0 < (x : ℚ).num.natAbs :=
    Nat.pos_of_ne_zero
      (Int.natAbs_ne_zero.mpr
        (Rat.num_ne_zero.mpr x.ne_zero))
  have hdenPos :
      0 < (x : ℚ).den :=
    Nat.pos_of_ne_zero (x : ℚ).den_ne_zero
  have hqNum :
      ¬ q.1 ∣ (x : ℚ).num.natAbs :=
    Nat.not_dvd_of_pos_of_lt hnumPos hnumLt
  have hqDen :
      ¬ q.1 ∣ (x : ℚ).den :=
    Nat.not_dvd_of_pos_of_lt hdenPos hdenLt
  rw [padicValRat_def, padicValInt,
    multiplicity_eq_zero_of_not_dvd hqNum,
    multiplicity_eq_zero_of_not_dvd hqDen]
  norm_num

@[simp]
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes)
    (hq :
      q ∉ rationalPrimeFactorizationPrimeSupport x p) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q = 1 := by
  have hqp : q ≠ p := by
    intro h
    subst q
    exact hq
      (mem_rationalPrimeFactorizationPrimeSupport x p)
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
      p q hqp k x,
    padicValRat_eq_zero_of_not_mem_rationalPrimeFactorizationPrimeSupport
      x p q hq]
  simp only [neg_zero, zpow_zero]

theorem
    rationalCyclotomicPrincipalFinitePlaceCharacters_hasFiniteMulSupport
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    HasFiniteMulSupport
      (rationalCyclotomicPrincipalFinitePlaceCharacter p k x) := by
  rw [HasFiniteMulSupport]
  apply
    (rationalPrimeFactorizationPrimeSupport x p).finite_toSet.subset
  intro q hq
  by_contra hqSupport
  exact hq
    (rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
      p k x q hqSupport)

theorem
    rationalCyclotomicPrincipalAwayFinitePlaceCharacter_finprod_eq_factorizationProduct
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
      rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      ∏ q :
          ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
        (ZMod.unitOfCoprime q.1.1
          (q.1.2.coprime_iff_not_dvd.mpr
            (rationalPrime_not_dvd_pow_of_ne
              q.1 p (Finset.ne_of_mem_erase q.2) k))) ^
          (-padicValRat q.1.1 (x : ℚ)) := by
  let f : Nat.Primes → (ZMod (p.1 ^ k))ˣ :=
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x
  have hfinprod :
      (∏ᶠ (q : Nat.Primes) (_ : q ≠ p), f q) =
        ∏ q ∈
            (rationalPrimeFactorizationPrimeSupport x p).erase p,
          f q := by
    apply finprod_cond_eq_prod_of_cond_iff
    intro q hq
    constructor
    · intro hqp
      rw [Finset.mem_erase]
      refine ⟨hqp, ?_⟩
      by_contra hqSupport
      exact hq
        (rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
          p k x q hqSupport)
    · intro hqSupport
      exact (Finset.mem_erase.mp hqSupport).1
  calc
    (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
        rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
        ∏ q ∈
            (rationalPrimeFactorizationPrimeSupport x p).erase p,
          f q := hfinprod
    _ =
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          f q.1 := by
      exact
        (Finset.prod_coe_sort
          ((rationalPrimeFactorizationPrimeSupport x p).erase p)
          f).symm
    _ =
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.1.1
            (q.1.2.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.1 p (Finset.ne_of_mem_erase q.2) k))) ^
            (-padicValRat q.1.1 (x : ℚ)) := by
      apply Finset.prod_congr rfl
      intro q _
      change rationalCyclotomicPrincipalFinitePlaceCharacter p k x q.1 = _
      exact rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
        p q.1 (Finset.ne_of_mem_erase q.2) k x

theorem
    rationalPrimeUnitCharacter_mul_principalAwayFactorizationProduct_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.1.1
            (q.1.2.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.1 p (Finset.ne_of_mem_erase q.2) k))) ^
            (-padicValRat q.1.1 (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    padicIntUnitOfRat_rationalPrimeUnit_mul_primeSupportInverseFactors_toZModPow
      x p k

private noncomputable def rationalCyclotomicPrincipalHeightOneCharacterFinprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (ZMod (p.1 ^ k))ˣ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
    rationalCyclotomicPrincipalHeightOneCharacter p k x v

private theorem
    rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        rationalCyclotomicPrincipalHeightOneCharacter p k x v := by
  rfl

private theorem rationalCyclotomicPrincipalHeightOneCharacterFinprod_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  calc
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalCyclotomicPrincipalHeightOneCharacter p k x v :=
      rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod p k x
    _ = _ := by
      apply finprod_congr
      intro v
      exact rationalCyclotomicPrincipalHeightOneCharacter_spec p k x v

private theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_eq_namedFinprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
          rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x := by
  rw [mul_finprod_cond_ne p
    (rationalCyclotomicPrincipalFinitePlaceCharacters_hasFiniteMulSupport
      p k x)]
  calc
    (∏ᶠ q : Nat.Primes,
        rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
        ∏ᶠ q : Nat.Primes,
          rationalCyclotomicPrincipalHeightOneCharacter p k x
            ((Rat.HeightOneSpectrum.primesEquiv
              (R := 𝓞 ℚ)).symm q) := by
      apply finprod_congr
      intro q
      exact rationalCyclotomicPrincipalFinitePlaceCharacter_spec p k x q
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalCyclotomicPrincipalHeightOneCharacter p k x v :=
      finprod_comp_equiv
        (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm
    _ = rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x :=
      (rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod
        p k x).symm

theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_finprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
          rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  exact
    (rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_eq_namedFinprod
      p k x).trans
      (rationalCyclotomicPrincipalHeightOneCharacterFinprod_spec p k x)

theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_factorizationProduct
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.1.1
            (q.1.2.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.1 p (Finset.ne_of_mem_erase q.2) k))) ^
            (-padicValRat q.1.1 (x : ℚ))) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  rw [
    ←
      rationalCyclotomicPrincipalAwayFinitePlaceCharacter_finprod_eq_factorizationProduct
        p k x]
  exact
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_finprod
      p k x

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicPrincipalPrimeFactor
section
open scoped Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) := by
  cases k with
  | zero =>
      apply Units.ext
      change (_ : ZMod 1) = _
      exact Subsingleton.elim _ _
  | succ n =>
      exact
        rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime_succ_formula
          p n x

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicPrincipalProduct
section
open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

local instance rationalCyclotomicPrincipalProductPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalProductPrimePowerFiniteDimensional
    (p : Nat.Primes) (k : ℕ) :
    FiniteDimensional ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalProductPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
    IsAbelianGalois ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicLevelIsAbelianGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

noncomputable local instance
    rationalCyclotomicPrincipalProductLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional m

noncomputable local instance
    rationalCyclotomicPrincipalProductLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois m

theorem rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x)))) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    (rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_factorizationProduct
      p k x).symm.trans
      ((congrArg (fun u => u * _)
        (rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime
          p k x)).trans
        (rationalPrimeUnitCharacter_mul_principalAwayFactorizationProduct_eq_sign
          p k x))

theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart
              (IdeleGroup.principalIdele ℚ x))) p) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    (rationalCyclotomicGlobalArtin_character_toZModPow_finitePart_eq_finprod
      (IdeleGroup.principalIdele ℚ x) p k).trans
      (rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign p k x)

theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_sq
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (KummerTheory.rationalCyclotomicCharacterPrimeProduct
            (infiniteGlobalArtinMonoidHom
              ℚ KummerTheory.rationalCyclotomicField
              (rationalIdeleFinitePart
                (IdeleGroup.principalIdele ℚ x))) p) ^ 2 =
      1 := by
  exact
    (congrArg (fun u => u ^ 2)
      (rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_eq_sign
        p k x)).trans
      (rationalSignPadicUnit_toZModPow_sq x p k)

theorem rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart
          (IdeleGroup.principalIdele ℚ x)) =
      1 := by
  apply
    rationalCyclotomicZHatIdeleValue_eq_one_of_character_reductions
  intro p k
  exact
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_sq
      p k x

@[simp]
theorem rationalCyclotomicZHatIdeleValue_principalIdele_eq_one
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (IdeleGroup.principalIdele ℚ x) =
      1 := by
  exact
    (rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart x).trans
      (rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one x)

@[simp]
theorem normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero
    (K : Type) [Field K] [NumberField K] (x : Kˣ) :
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x)) =
      0 := by
  exact
    (normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero_iff_finitePart
      K x).2
      (rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one
        (Units.map (Algebra.norm ℚ) x))

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleClassValuation
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

noncomputable local instance cyclotomicValuationIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

public noncomputable def ideleClassContinuousQuotientLift
    {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) : (A ⧸ N) →ₜ* B := by
  let φ : (A ⧸ N) →* B := QuotientGroup.lift N f.toMonoidHom hN
  have hcomp :
      Continuous (fun a : A => φ (QuotientGroup.mk' N a)) := by
    refine f.continuous_toFun.congr (fun a => ?_)
    change f.toMonoidHom a = φ (QuotientGroup.mk' N a)
    exact (QuotientGroup.lift_mk N hN a).symm
  exact
    { toMonoidHom := φ
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk
          (G := A) (N := N)).continuous_iff.2 hcomp }

@[simp]
public theorem ideleClassContinuousQuotientLift_mk
    {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) (a : A) :
    ideleClassContinuousQuotientLift N f hN
        (QuotientGroup.mk' N a) =
      f a := by
  change QuotientGroup.lift N f.toMonoidHom hN
      (QuotientGroup.mk' N a) = f a
  exact QuotientGroup.lift_mk N hN a

public theorem rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker :
    IdeleGroup.principalSubgroup ℚ ≤
      rationalCyclotomicZHatIdeleValue.toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  exact rationalCyclotomicZHatIdeleValue_principalIdele_eq_one x

noncomputable def rationalCyclotomicZHatIdeleClassValueContinuousMul :
    IdeleClassGroup ℚ →ₜ* Multiplicative ZHat :=
  ideleClassContinuousQuotientLift
    (IdeleGroup.principalSubgroup ℚ)
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker

@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuousMul_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuousMul
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup ℚ) a) =
      rationalCyclotomicZHatIdeleValue a :=
  ideleClassContinuousQuotientLift_mk
    (IdeleGroup.principalSubgroup ℚ)
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker a

noncomputable def rationalCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup ℚ) →ₜ+ ZHat where
  __ := MonoidHom.toAdditiveLeft
    rationalCyclotomicZHatIdeleClassValueContinuousMul.toMonoidHom
  continuous_toFun := continuous_toAdd.comp
    (rationalCyclotomicZHatIdeleClassValueContinuousMul.continuous_toFun.comp
      continuous_toMul)

@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup ℚ) a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a) := by
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleClassValueContinuousMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup ℚ) a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a)
  rw [rationalCyclotomicZHatIdeleClassValueContinuousMul_mk]

variable (K : Type) [Field K] [NumberField K]

public theorem
    normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker :
    IdeleGroup.principalSubgroup K ≤
      (normalizedCyclotomicZHatIdeleValueContinuousMul K).toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  change
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul (IdeleGroup.principalIdele K x)) =
      0
  exact normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero K x

noncomputable def normalizedCyclotomicZHatIdeleClassValueContinuousMul :
    IdeleClassGroup K →ₜ* Multiplicative ZHat :=
  ideleClassContinuousQuotientLift
    (IdeleGroup.principalSubgroup K)
    (normalizedCyclotomicZHatIdeleValueContinuousMul K)
    (normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker K)

@[simp]
theorem normalizedCyclotomicZHatIdeleClassValueContinuousMul_mk
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleClassValueContinuousMul K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      Multiplicative.ofAdd
        (normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)) := by
  exact
    ideleClassContinuousQuotientLift_mk
      (IdeleGroup.principalSubgroup K)
      (normalizedCyclotomicZHatIdeleValueContinuousMul K)
      (normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker K) a

noncomputable def normalizedCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup K) →ₜ+ ZHat where
  __ := MonoidHom.toAdditiveLeft
    (normalizedCyclotomicZHatIdeleClassValueContinuousMul K).toMonoidHom
  continuous_toFun := continuous_toAdd.comp
    ((normalizedCyclotomicZHatIdeleClassValueContinuousMul K).continuous_toFun.comp
      continuous_toMul)

@[simp]
theorem normalizedCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul a) := by
  change
    Multiplicative.toAdd
        (normalizedCyclotomicZHatIdeleClassValueContinuousMul K
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul a)
  rw [normalizedCyclotomicZHatIdeleClassValueContinuousMul_mk]
  rfl

@[simp]
theorem
    infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
    (x : Kˣ) :
    infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K)
        (IdeleGroup.principalIdele K x) =
      1 := by
  apply numberFieldCyclotomicZHatCompositumRestriction_injective K
  rw [
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    IdeleGroup.norm_principalIdele]
  apply rationalCyclotomicZHatFieldGalEquivZHat.injective
  simpa only [
    rationalCyclotomicZHatIdeleValue_apply,
    map_one] using
    (rationalCyclotomicZHatIdeleValue_principalIdele_eq_one
      (Units.map (Algebra.norm ℚ) x))

noncomputable def
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatCompositum K / K) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup K)
    (infiniteGlobalArtinMonoidHom K
      (numberFieldCyclotomicZHatCompositum K)).toMonoidHom
    (by
      rintro _ ⟨x, rfl⟩
      exact
        infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
          K x)

@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K) a := by
  rw [numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate
    (c : IdeleClassGroup K) :
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (numberFieldCyclotomicZHatCompositumRestriction K
            (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom
              K c))) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) := by
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  rw [
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]
  change
    cyclotomicZHatNormComposite K (Additive.ofMul a) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a)
  exact
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a)).symm

@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_eq_one_iff
    (c : IdeleClassGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K c =
        1 ↔
      normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) =
        0 := by
  constructor
  · intro hc
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc] at hcoordinate
    have hcoordinate' :
        0 =
        cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) := by
      simpa only [map_one, toAdd_one] using hcoordinate
    apply
      zHatMulNat_injective
        (cyclotomicZHatIntersectionDegree_pos K)
    change
      cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) =
        cyclotomicZHatIntersectionDegree K • (0 : ZHat)
    simpa only [smul_zero] using hcoordinate'.symm
  · intro hc
    apply numberFieldCyclotomicZHatCompositumRestriction_injective K
    apply rationalCyclotomicZHatFieldGalEquivZHat.injective
    apply Multiplicative.ext
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc, smul_zero] at hcoordinate
    simpa only [map_one, toAdd_one] using hcoordinate

noncomputable local instance
    cyclotomicIdeleClassValuation_rationalCyclotomicZHatFieldAlgebra :
    Algebra ℚ rationalCyclotomicZHatField :=
  DivisionRing.toRatAlgebra

noncomputable local instance
    numberFieldCyclotomicZHatFiniteLayerNumberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  NumberField.of_module_finite K
    (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)

public structure NumberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Type where
  toMonoidHom :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K)
  principal (x : Kˣ) :
    toMonoidHom (IdeleGroup.principalIdele K x) = 1
  restriction (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      toMonoidHom a

public theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (IdeleGroup.principalIdele K x) =
      1 := by
  have hprojection :
      AlgEquiv.restrictNormalHom
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K)
            (IdeleGroup.principalIdele K x)) =
        globalArtinMonoidHom
          (K := K)
          (L :=
            numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (IdeleGroup.principalIdele K x) :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
      (numberFieldCyclotomicZHatCompositum K) (IdeleGroup.principalIdele K x)
  calc
    globalArtinMonoidHom
          (K := K)
          (L :=
            numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (IdeleGroup.principalIdele K x) =
        AlgEquiv.restrictNormalHom
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K)
            (IdeleGroup.principalIdele K x)) :=
      hprojection.symm
    _ = AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) 1 := by
      rw [
        infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele]
    _ = 1 := map_one
      (AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E))

public theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E) a :=
  restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K
    (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
    (numberFieldCyclotomicZHatCompositum K) a

public noncomputable def
    numberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberFieldCyclotomicZHatFiniteLayerArtinData K E where
  toMonoidHom :=
    globalArtinMonoidHom
      (K := K)
      (L := numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
  principal :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E
  restriction :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
      K E

noncomputable def
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) :=
  (numberFieldCyclotomicZHatFiniteLayerArtinData K E).toMonoidHom

@[simp]
theorem
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E
        (IdeleGroup.principalIdele K x) =
      1 := by
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).principal x

public theorem
    numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup.principalSubgroup K ≤
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E).ker := by
  rintro _ ⟨x, rfl⟩
  exact
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E x

noncomputable def
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) := by
  exact
    QuotientGroup.lift
      (IdeleGroup.principalSubgroup K)
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E)

@[simp]
theorem
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E a := by
  rw [numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom]
  exact
    QuotientGroup.lift_mk
      (IdeleGroup.principalSubgroup K)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E)
      a

theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_restrict
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    (AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)).comp
        (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K) =
      numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro c
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  rw [
    MonoidHom.comp_apply,
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk]
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).restriction a

theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  have hToAdd :
      Function.Surjective
        (Multiplicative.toAdd :
          Multiplicative ZHat → ZHat) :=
    fun z => ⟨Multiplicative.ofAdd z, rfl⟩
  have hidele :
      DenseRange
        (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (b : IdeleGroup ℚ))) :=
    hToAdd.denseRange.comp
      rationalCyclotomicZHatIdeleValue_normOne_denseRange
      continuous_toAdd
  apply hidele.mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := ℚ) :=
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup ℚ)
        (b : IdeleGroup ℚ),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup ℚ)).2 b.2⟩
  refine ⟨c, ?_⟩
  simp only [c,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]

theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul (c : IdeleClassGroup ℚ))
  have hf : Continuous f := by
    exact
      (rationalCyclotomicZHatIdeleClassValueContinuous.continuous_toFun).comp
        (continuous_ofMul.comp continuous_subtype_val)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : DenseRange f := by
    simpa only [f] using
      rationalCyclotomicZHatIdeleClassValue_normOne_denseRange
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_range]
    trivial
  rwa [hclosed.closure_eq] at hz

theorem rationalCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      rationalCyclotomicZHatIdeleClassValueContinuous := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective z
  exact ⟨Additive.ofMul (c : IdeleClassGroup ℚ), hc⟩

theorem normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  apply
    (normalizedCyclotomicZHatIdeleValue_normOne_denseRange K).mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := K) :=
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (b : IdeleGroup K),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup K)).2 b.2⟩
  refine ⟨c, ?_⟩
  simp only [c,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]

theorem normalizedCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
      normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K))
  have hf : Continuous f := by
    exact
      (normalizedCyclotomicZHatIdeleClassValueContinuous K).continuous_toFun.comp
        (continuous_ofMul.comp continuous_subtype_val)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : Dense (Set.range f) := by
    change DenseRange f
    simpa only [f] using
      (normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange K)
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_eq]
    trivial
  rwa [hclosed.closure_eq] at hz

theorem normalizedCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatIdeleClassValueContinuous K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  exact ⟨Additive.ofMul (c : IdeleClassGroup K), hc⟩

@[simp]
theorem normalizedCyclotomicZHatIdeleClassValue_range :
    (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom
    (normalizedCyclotomicZHatIdeleClassValue_surjective K)

@[simp]
theorem rationalCyclotomicZHatIdeleClassValue_range :
    rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom
    rationalCyclotomicZHatIdeleClassValue_surjective

theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
    (c : Additive (IdeleClassGroup K)) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase ℚ K
            (Additive.toMul c))) := by
  obtain ⟨a, ha⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) (Additive.toMul c)
  have hc :
      c =
        Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a) := by
    apply Additive.ext
    exact ha.symm
  rw [hc, normalizedCyclotomicZHatIdeleClassValueContinuous_mk,
    toMul_ofMul,
    ideleClassNorm_mk,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]
  simpa only [cyclotomicZHatNormComposite_apply] using
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a))

noncomputable def rationalCyclotomicZHatIdeleClassNormComposite :
    Additive (IdeleClassGroup K) →+ ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      (MonoidHom.toAdditive (OrdinaryIdeleClass.normToBase ℚ K))

@[simp]
theorem rationalCyclotomicZHatIdeleClassNormComposite_apply
    (c : Additive (IdeleClassGroup K)) :
    rationalCyclotomicZHatIdeleClassNormComposite K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase ℚ K
            (Additive.toMul c))) :=
  rfl

theorem rationalCyclotomicZHatIdeleClassNormComposite_range :
    (rationalCyclotomicZHatIdeleClassNormComposite K).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatIdeleClassValueContinuous K c,
        AddSubgroup.mem_top _, ?_⟩
    simpa only [
      rationalCyclotomicZHatIdeleClassNormComposite_apply] using
      (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
        K c)
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      rationalCyclotomicZHatIdeleClassNormComposite K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatIdeleClassValueContinuous K c := by
        simpa only [
          rationalCyclotomicZHatIdeleClassNormComposite_apply] using
          (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
            K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

noncomputable def normalizedCyclotomicZHatNormOneIdeleClassValue :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  ((normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom).comp
      (MonoidHom.toAdditive
        (IdeleClassGroup.normOneSubgroup (K := K)).subtype)

theorem normalizedCyclotomicZHatNormOneIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatNormOneIdeleClassValue K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  refine ⟨Additive.ofMul c, ?_⟩
  change
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K)) =
      z
  exact hc

noncomputable def rationalCyclotomicZHatNormOneIdeleClassNormComposite :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      (MonoidHom.toAdditive
        ((IdeleClassGroup.normOneSubgroup (K := ℚ)).subtype.comp
          (IdeleClassGroup.normOneNorm ℚ K)))

theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
    (c : Additive
      (IdeleClassGroup.normOneSubgroup (K := K))) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatNormOneIdeleClassValue K c =
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c := by
  change
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul
            ((Additive.toMul c :
                IdeleClassGroup.normOneSubgroup (K := K)) :
              IdeleClassGroup K)) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          ((IdeleClassGroup.normOneNorm ℚ K
              (Additive.toMul c) :
            IdeleClassGroup.normOneSubgroup (K := ℚ)) :
            IdeleClassGroup ℚ))
  rw [IdeleClassGroup.normOneNorm_apply]
  exact
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
      K
      (Additive.ofMul
        ((Additive.toMul c :
            IdeleClassGroup.normOneSubgroup (K := K)) :
          IdeleClassGroup K))

theorem
    rationalCyclotomicZHatNormOneIdeleClassNormComposite_range :
    (rationalCyclotomicZHatNormOneIdeleClassNormComposite K).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatNormOneIdeleClassValue K c,
        AddSubgroup.mem_top _, ?_⟩
    exact
      cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
        K c
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatNormOneIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatNormOneIdeleClassValue K c :=
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
          K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

noncomputable def rationalCyclotomicZHatValuation :
    KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (ClassFormation.baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) →+
      ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      rationalIdeleClassEquivBaseFixed.symm.toAddMonoidHom

theorem rationalCyclotomicZHatValuation_surjective :
    Function.Surjective rationalCyclotomicZHatValuation := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_surjective z
  refine ⟨rationalIdeleClassEquivBaseFixed c, ?_⟩
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (rationalIdeleClassEquivBaseFixed c)) =
      z
  rw [rationalIdeleClassEquivBaseFixed.symm_apply_apply]
  exact hc

@[simp]
theorem rationalCyclotomicZHatValuation_range :
    rationalCyclotomicZHatValuation.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    rationalCyclotomicZHatValuation
    rationalCyclotomicZHatValuation_surjective

theorem rationalCyclotomicZHatValuation_integer_mem_range
    (m : ℤ) :
    (Int.castRingHom ZHat) m ∈
      rationalCyclotomicZHatValuation.range := by
  rw [rationalCyclotomicZHatValuation_range]
  exact AddSubgroup.mem_top _

theorem
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (canonicalValueQuotientMap
        rationalCyclotomicZHatValuation.range n hn) := by
  rw [rationalCyclotomicZHatValuation_range]
  exact canonicalValueQuotientMap_top_bijective n hn

section AbstractFixedFieldNormRange

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalCyclotomicFiniteAbstractFieldQuotientFinite :
    Finite
      ((ClassFormation.baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (ClassFormation.baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (ClassFormation.le_baseField H.field)) :=
  H.finite

public theorem cyclotomicValuationAbstractFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

public theorem cyclotomicValuationAbstractFixedFieldNumberField :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
    cyclotomicValuationAbstractFixedFieldFiniteDimensional H
  exact NumberField.of_module_finite ℚ
    (LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field)

theorem
    rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let : FiniteDimensional ℚ F :=
      cyclotomicValuationAbstractFixedFieldFiniteDimensional H
    let : NumberField F :=
      cyclotomicValuationAbstractFixedFieldNumberField H
    (rationalCyclotomicZHatIdeleClassNormComposite F).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  intro F hfinite hnumberField
  clear hfinite
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree H
  rw [rationalCyclotomicZHatIdeleClassNormComposite_range]
  exact
    congrArg
      (fun n : ℕ => nsmulImage (⊤ : AddSubgroup ZHat) n)
      hdegree

theorem rationalCyclotomicZHatValuation_normToBase_range :
    (rationalCyclotomicZHatValuation.comp
      (normToBase rationalIdeleClassRepresentation H.field)).range =
      nsmulImage rationalCyclotomicZHatValuation.range
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    cyclotomicValuationAbstractFixedFieldNumberField H
  let eF :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H.field
  have heval
      (c : Additive (IdeleClassGroup F)) :
      (rationalCyclotomicZHatValuation.comp
          (normToBase rationalIdeleClassRepresentation H.field))
          (eF c) =
        rationalCyclotomicZHatIdeleClassNormComposite F c := by
    change
      rationalCyclotomicZHatIdeleClassValueContinuous
          (rationalIdeleClassEquivBaseFixed.symm
            (normToBase rationalIdeleClassRepresentation H.field
              (eF c))) =
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul
            (OrdinaryIdeleClass.normToBase ℚ F
              (Additive.toMul c)))
    exact congrArg
      rationalCyclotomicZHatIdeleClassValueContinuous
      (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
        H c)
  have htransport :
      (rationalCyclotomicZHatValuation.comp
        (normToBase rationalIdeleClassRepresentation H.field)).range =
        (rationalCyclotomicZHatIdeleClassNormComposite F).range := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := eF.surjective a
      exact ⟨c, (heval c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨eF c, heval c⟩
  calc
    (rationalCyclotomicZHatValuation.comp
        (normToBase rationalIdeleClassRepresentation H.field)).range =
        (rationalCyclotomicZHatIdeleClassNormComposite F).range :=
      htransport
    _ =
        nsmulImage (⊤ : AddSubgroup ZHat)
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      simpa only [F] using
        (rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range
          H)
    _ =
        nsmulImage rationalCyclotomicZHatValuation.range
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      rw [rationalCyclotomicZHatValuation_range]

end AbstractFixedFieldNormRange

noncomputable local instance
    cyclotomicValuationFiniteAbstractFixedFieldFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

noncomputable local instance
    cyclotomicValuationFiniteAbstractFixedFieldNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
  NumberField.of_module_finite ℚ _

noncomputable def rationalCyclotomicIdeleClassValuationData :
    ValuationData
      rationalCyclotomicDegreeData
      rationalIdeleClassRepresentation where
  toAddMonoidHom :=
    rationalCyclotomicZHatValuation
  integers_mem :=
    rationalCyclotomicZHatValuation_integer_mem_range
  canonical_value_quotient_bijective :=
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
  norm_range := by
    intro H
    exact rationalCyclotomicZHatValuation_normToBase_range H

theorem rationalCyclotomicZHatValuation_normToBase_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalCyclotomicZHatValuation
        (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)) =
      rationalCyclotomicZHatIdeleClassNormComposite
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    cyclotomicValuationAbstractFixedFieldNumberField H
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase rationalIdeleClassRepresentation H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase ℚ F
            (Additive.toMul c)))
  exact congrArg
    rationalCyclotomicZHatIdeleClassValueContinuous
    (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
      H c)

@[simp]
theorem
    rationalCyclotomicIdeleClassValuationData_valuationAt_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    ((rationalCyclotomicIdeleClassValuationData.valuationAt H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
          rationalCyclotomicIdeleClassValuationData.valueGroup) :
        ZHat) =
      normalizedCyclotomicZHatIdeleClassValueContinuous
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree
      H
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    cyclotomicValuationAbstractFixedFieldNumberField H
  apply
    zHatMulNat_injective
      (H.residueDegree rationalCyclotomicDegreeData).pos
  calc
    (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          ((rationalCyclotomicIdeleClassValuationData.valuationAt H
              (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
                rationalCyclotomicIdeleClassValuationData.valueGroup) :
            ZHat) =
        rationalCyclotomicIdeleClassValuationData.normCompositeAt H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) := by
      exact
        rationalCyclotomicIdeleClassValuationData.residueDegree_nsmul_dividedAt
          H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)
    _ =
        rationalCyclotomicZHatIdeleClassNormComposite F c :=
      rationalCyclotomicZHatValuation_normToBase_fixed_apply H c
    _ =
        cyclotomicZHatIntersectionDegree F •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      simpa only [
        rationalCyclotomicZHatIdeleClassNormComposite_apply] using
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
          F c).symm
    _ =
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      exact
        congrArg
          (fun n : ℕ =>
            n • normalizedCyclotomicZHatIdeleClassValueContinuous F c)
          hdegree

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.RationalComplexification
section
open scoped BigOperators Classical IsMulCommutative NumberField
open NumberField IsDedekindDomain
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

def rationalComplexificationPrime : Nat.Primes :=
  ⟨2, Nat.prime_two⟩

abbrev rationalComplexificationCyclotomicOrder : ℕ+ :=
  ⟨rationalComplexificationPrime.1 ^ 2,
    pow_pos rationalComplexificationPrime.2.pos 2⟩

local instance rationalComplexificationPrimeFact :
    Fact rationalComplexificationPrime.1.Prime :=
  ⟨rationalComplexificationPrime.2⟩

local instance rationalComplexificationPrimeSquareNeZero :
    NeZero (rationalComplexificationPrime.1 ^ 2) :=
  ⟨pow_ne_zero 2 rationalComplexificationPrime.2.ne_zero⟩

abbrev rationalComplexificationCyclotomicField :
    IntermediateField ℚ KummerTheory.rationalCyclotomicField :=
  KummerTheory.rationalCyclotomicLevel
    rationalComplexificationCyclotomicOrder

noncomputable instance
    rationalComplexificationCyclotomicField_isCyclotomicFour :
    IsCyclotomicExtension {4} ℚ
      rationalComplexificationCyclotomicField := by
  change
    IsCyclotomicExtension
      {(rationalComplexificationCyclotomicOrder : ℕ)} ℚ
      rationalComplexificationCyclotomicField
  exact
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      rationalComplexificationCyclotomicOrder

noncomputable instance
    rationalComplexificationCyclotomicField_isCMField :
    NumberField.IsCMField rationalComplexificationCyclotomicField := by
  apply IsCyclotomicExtension.Rat.isCMField
    rationalComplexificationCyclotomicField
    (S := {4})
  exact
    ⟨4, Set.mem_singleton 4, by norm_num⟩

noncomputable local instance
    rationalComplexificationCyclotomicField_finiteDimensional :
    FiniteDimensional ℚ rationalComplexificationCyclotomicField :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    rationalComplexificationCyclotomicOrder

noncomputable local instance
    rationalComplexificationCyclotomicField_numberField :
    NumberField rationalComplexificationCyclotomicField :=
  KummerTheory.rationalCyclotomicLevel_numberField
    rationalComplexificationCyclotomicOrder

noncomputable local instance
    rationalComplexificationCyclotomicField_isAbelianGalois :
    IsAbelianGalois ℚ rationalComplexificationCyclotomicField :=
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois
    rationalComplexificationCyclotomicOrder

theorem complexI_isPrimitiveRoot_four :
    IsPrimitiveRoot Complex.I 4 := by
  convert Complex.isPrimitiveRoot_exp 4 (by norm_num) using 1
  calc
    Complex.I =
        Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) :=
      Complex.exp_pi_div_two_mul_I.symm
    _ = Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I / (4 : ℂ)) := by
      congr 1
      ring

def complexFourthRootField :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z : ℂ |
      ∃ n ∈ ({4} : Set ℕ), n ≠ 0 ∧ z ^ n = 1}

noncomputable instance complexFourthRootField_isCyclotomic :
    IsCyclotomicExtension {4} ℚ complexFourthRootField := by
  apply
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      ({4} : Set ℕ) ℚ ℂ
  intro n hn _hn0
  rw [Set.mem_singleton_iff] at hn
  subst n
  exact ⟨Complex.I, complexI_isPrimitiveRoot_four⟩

noncomputable instance complexFourthRootField_finiteDimensional :
    FiniteDimensional ℚ complexFourthRootField :=
  IsCyclotomicExtension.finiteDimensional
    ({4} : Set ℕ) ℚ complexFourthRootField

noncomputable instance complexFourthRootField_numberField :
    NumberField complexFourthRootField :=
  IsCyclotomicExtension.numberField
    ({4} : Set ℕ) ℚ complexFourthRootField

noncomputable def rationalComplexificationComplexEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      complexFourthRootField :=
  IsCyclotomicExtension.algEquiv
    ({4} : Set ℕ) ℚ
    rationalComplexificationCyclotomicField
    complexFourthRootField

theorem complexFourthRootField_map_complexConjugation :
    complexFourthRootField.map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      complexFourthRootField := by
  rw [complexFourthRootField, IntermediateField.adjoin_map]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨n, hn, hn0, hx⟩, rfl⟩
    refine ⟨n, hn, hn0, ?_⟩
    rw [← map_pow, hx, map_one]
  · intro hz
    refine ⟨star z, ?_, ?_⟩
    rcases hz with ⟨n, hn, hn0, hz⟩
    refine ⟨n, hn, hn0, ?_⟩
    rw [← star_pow, hz, star_one]
    change star (star z) = z
    exact star_star z

theorem rationalComplexification_chosenInfinitePlace_isRamified :
    (chosenInfinitePlaceAbove
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace).IsRamified ℚ := by
  rw [InfinitePlace.isRamified_iff,
    chosenInfinitePlaceAbove_comap
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace]
  exact
    ⟨IsTotallyComplex.isComplex _, Rat.isReal_infinitePlace⟩

theorem
    rationalComplexification_galoisGroup_card :
    Nat.card
        (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
          rationalComplexificationCyclotomicField) =
      2 := by
  calc
    Nat.card
          (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
            rationalComplexificationCyclotomicField) =
        Module.finrank ℚ rationalComplexificationCyclotomicField :=
      IsGalois.card_aut_eq_finrank
        ℚ rationalComplexificationCyclotomicField
    _ =
        (rationalComplexificationCyclotomicOrder : ℕ).totient := by
      exact
        IsCyclotomicExtension.finrank
          rationalComplexificationCyclotomicField
          (Polynomial.cyclotomic.irreducible_rat (by
            change 0 < 2 ^ 2
            norm_num))
    _ = 2 := by
      change (2 ^ 2).totient = 2
      rw [Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
      norm_num

theorem
    rationalPrincipalInfiniteComponent_realCoordinate
    (x : ℚˣ) :
    InfinitePlace.Completion.ringEquivRealOfIsReal
        Rat.isReal_infinitePlace
        ((IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion) =
      (x : ℚ) := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  rw [IdeleGroup.infiniteComponent_principalIdele]
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  simp only [WithAbs.equiv_apply, eq_ratCast]

theorem
    rationalComplexificationPrincipalInfiniteArtin_eq_one_of_num_pos
    (x : ℚˣ) (hx : 0 < (x : ℚ).num) :
    chosenInfinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        Rat.infinitePlace
        (IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x)) =
      1 := by
  apply
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := ℚ)
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace Rat.isReal_infinitePlace
  rw [rationalPrincipalInfiniteComponent_realCoordinate]
  exact_mod_cast Rat.num_pos.mp hx

theorem
    rationalComplexificationPrincipalInfiniteArtin_ne_one_of_num_neg
    (x : ℚˣ) (hx : (x : ℚ).num < 0) :
    chosenInfinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        Rat.infinitePlace
        (IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x)) ≠
      1 := by
  let E := rationalComplexificationCyclotomicField
  let v := Rat.infinitePlace
  let w := chosenInfinitePlaceAbove (L := E) v
  have hw :
      w.comap (algebraMap ℚ E) = v :=
    chosenInfinitePlaceAbove_comap (L := E) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace ℚ => q.1) hw⟩
  intro htrivial
  have hnorm :
      IdeleGroup.infiniteComponent v
          (IdeleGroup.principalIdele ℚ x) ∈
        infiniteTensorNormSubgroup
          (K := ℚ) (L := E) v := by
    rw [← chosenInfinitePlaceArtinMonoidHom_ker
      (K := ℚ) (L := E) v]
    exact htrivial
  rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
    (K := ℚ) (L := E) v w hw] at hnorm
  obtain ⟨z, hz⟩ := hnorm
  have hpositive :=
    infinitePlace_normUnits_real_complex_pos
      (K := ℚ) v w hw
      Rat.isReal_infinitePlace
      rationalComplexification_chosenInfinitePlace_isRamified.isComplex
      z
  rw [hz] at hpositive
  rw [rationalPrincipalInfiniteComponent_realCoordinate] at hpositive
  have hxReal : (((x : ℚ) : ℝ) ≤ 0) := by
    exact_mod_cast (Rat.num_neg.mp hx).le
  exact (not_lt_of_ge hxReal) hpositive

private noncomputable def rationalComplexificationCharacter :
    (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
        rationalComplexificationCyclotomicField) ≃*
      (ZMod (rationalComplexificationPrime.1 ^ 2))ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod
    (rationalComplexificationPrime.1 ^ 2)
    rationalComplexificationCyclotomicField
    (hK :=
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
        rationalComplexificationCyclotomicOrder)

private theorem rationalComplexificationCharacter_apply
    (σ : rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationCyclotomicField) :
    rationalComplexificationCharacter σ =
      IsCyclotomicExtension.Rat.galEquivZMod
        (rationalComplexificationPrime.1 ^ 2)
        rationalComplexificationCyclotomicField
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            rationalComplexificationCyclotomicOrder) σ :=
  rfl

private theorem rationalComplexificationFiniteArtin_character
    (x : ℚˣ) :
    rationalComplexificationCharacter
        (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L := rationalComplexificationCyclotomicField)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) =
      Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) := by
  have hmap :=
    MonoidHom.map_finprod
      rationalComplexificationCharacter.toMonoidHom
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.principalIdele ℚ x))
  calc
    rationalComplexificationCharacter
          (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
            chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := rationalComplexificationCyclotomicField)
              v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele ℚ x))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalComplexificationCharacter
            (chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := rationalComplexificationCyclotomicField)
              v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele ℚ x))) :=
      hmap
    _ = _ := by
      rw [← rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign
        rationalComplexificationPrime 2 x]
      apply finprod_congr
      intro v
      rw [rationalComplexificationCharacter_apply]

private theorem rationalComplexification_existsUnique_nontrivial :
    ∃! σ :
      rationalComplexificationCyclotomicField ≃ₐ[ℚ]
        rationalComplexificationCyclotomicField,
      σ ≠ 1 := by
  rw [← Nat.card_eq_two_iff' (1 :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationCyclotomicField)]
  exact rationalComplexification_galoisGroup_card

private theorem rationalComplexification_signCharacter_ne_one_of_num_neg
    (x : ℚˣ) (hx : (x : ℚ).num < 0) :
    Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) ≠
      1 := by
  intro h
  have hval := congrArg Units.val h
  rw [rationalSignPadicUnit_toZModPow_val] at hval
  rw [Int.sign_eq_neg_one_of_neg hx] at hval
  norm_num [rationalComplexificationPrime] at hval
  exact (by decide : (-1 : ZMod (2 ^ 2)) ≠ 1) hval

private theorem rationalComplexification_signCharacter_eq_one_of_num_pos
    (x : ℚˣ) (hx : 0 < (x : ℚ).num) :
    Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) =
      1 := by
  apply Units.ext
  rw [rationalSignPadicUnit_toZModPow_val]
  rw [Int.sign_eq_one_of_pos hx]
  norm_num

@[simp]
theorem rationalComplexificationGlobalArtin_principalIdele
    (x : ℚˣ) :
    globalArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.principalIdele ℚ x) =
      1 := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  let u :=
    IdeleGroup.infiniteComponent
      Rat.infinitePlace
      (IdeleGroup.principalIdele ℚ x)
  let infiniteFactor :=
    chosenInfinitePlaceArtinMonoidHom
      (K := ℚ)
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace u
  let finiteFactor :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
      chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        v
        (IdeleGroup.finiteComponent v
          (IdeleGroup.principalIdele ℚ x))
  change infiniteFactor * finiteFactor = 1
  let character :=
    rationalComplexificationCharacter
  have hfiniteCharacter :
      character finiteFactor =
        Units.map (PadicInt.toZModPow 2).toMonoidHom
          (rationalSignPadicUnit x rationalComplexificationPrime) := by
    simpa only [character, finiteFactor] using
      rationalComplexificationFiniteArtin_character x
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  have hunique :=
    rationalComplexification_existsUnique_nontrivial
  rcases lt_or_gt_of_ne hnum with hnegative | hpositive
  · have hinfinite : infiniteFactor ≠ 1 := by
      simpa only [infiniteFactor, u] using
        rationalComplexificationPrincipalInfiniteArtin_ne_one_of_num_neg
          x hnegative
    have hsign :
        Units.map (PadicInt.toZModPow 2).toMonoidHom
            (rationalSignPadicUnit x rationalComplexificationPrime) ≠
          1 :=
      rationalComplexification_signCharacter_ne_one_of_num_neg
        x hnegative
    have hfinite : finiteFactor ≠ 1 := by
      intro h
      apply hsign
      rw [← hfiniteCharacter, h, map_one]
    have heq : infiniteFactor = finiteFactor :=
      hunique.unique hinfinite hfinite
    have hinvNe : finiteFactor⁻¹ ≠ 1 :=
      inv_ne_one.mpr hfinite
    have hinvEq : finiteFactor⁻¹ = finiteFactor :=
      hunique.unique hinvNe hfinite
    calc
      infiniteFactor * finiteFactor =
          finiteFactor⁻¹ * finiteFactor := by
        rw [heq, hinvEq]
      _ = 1 := inv_mul_cancel finiteFactor
  · have hinfinite : infiniteFactor = 1 := by
      simpa only [infiniteFactor, u] using
        rationalComplexificationPrincipalInfiniteArtin_eq_one_of_num_pos
          x hpositive
    have hsign :
        Units.map (PadicInt.toZModPow 2).toMonoidHom
            (rationalSignPadicUnit x rationalComplexificationPrime) =
          1 :=
      rationalComplexification_signCharacter_eq_one_of_num_pos
        x hpositive
    have hfinite : finiteFactor = 1 := by
      apply character.injective
      rw [hfiniteCharacter, hsign, map_one]
    rw [hinfinite, hfinite, mul_one]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.InfinitePlaceOverfield
section
open scoped Classical IsMulCommutative
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K]
    [Field L] [NumberField L] [Algebra K L]

theorem complexEmbeddingFieldRange_map_complexConjugation
    (φ : L →+* ℂ)
    (σ : L ≃ₐ[K] L)
    (hσ : NumberField.ComplexEmbedding.IsConj φ σ) :
    φ.toRatAlgHom.fieldRange.map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      φ.toRatAlgHom.fieldRange := by
  rw [AlgHom.map_fieldRange]
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨σ x, ?_⟩
    exact hσ.eq x
  · rintro ⟨x, rfl⟩
    refine ⟨σ.symm x, ?_⟩
    calc
      (Complex.conjAe.restrictScalars ℚ)
          (φ (σ.symm x)) =
          φ (σ (σ.symm x)) :=
        (hσ.eq (σ.symm x)).symm
      _ = φ x := by rw [σ.apply_symm_apply]

variable
    [NumberField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]

def infinitePlaceComplexificationOverfield
    (v : InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom.fieldRange ⊔
    complexFourthRootField

noncomputable local instance
    infinitePlaceComplexificationOverfieldRationalAlgebra
    (v : InfinitePlace K) :
    Algebra ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield
    (K := K) (L := L) v).algebra'

noncomputable instance
    infinitePlaceComplexificationOverfield_finiteDimensional
    (v : InfinitePlace K) :
    FiniteDimensional ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  let : FiniteDimensional ℚ φ.fieldRange :=
    φ.equivFieldRange.toLinearEquiv.finiteDimensional
  exact
    IntermediateField.finiteDimensional_sup
      φ.fieldRange complexFourthRootField

noncomputable instance
    infinitePlaceComplexificationOverfield_numberField
    (v : InfinitePlace K) :
    NumberField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  NumberField.of_module_finite ℚ
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

noncomputable def infinitePlaceComplexificationOverfieldEmbedding
    (v : InfinitePlace K) :
    L →ₐ[ℚ]
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v :=
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  φ.codRestrict
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v).toSubalgebra
    (fun x =>
      (show
        φ.fieldRange ≤
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v from
        le_sup_left)
        (show φ x ∈ φ.fieldRange from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem infinitePlaceComplexificationOverfieldEmbedding_coe
    (v : InfinitePlace K) (x : L) :
    ((infinitePlaceComplexificationOverfieldEmbedding
        (K := K) (L := L) v x :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) : ℂ) =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v) x := by
  change
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom x =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v) x
  rfl

noncomputable instance
    infinitePlaceComplexificationOverfield_algebra
    (v : InfinitePlace K) :
    Algebra L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfieldEmbedding
    (K := K) (L := L) v).toRingHom.toAlgebra

noncomputable instance
    infinitePlaceComplexificationOverfield_smul
    (v : InfinitePlace K) :
    SMul L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield_algebra
    (K := K) (L := L) v).toSMul

instance
    infinitePlaceComplexificationOverfield_ratScalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (infinitePlaceComplexificationOverfieldEmbedding
      (K := K) (L := L) v).comp_algebraMap.symm

noncomputable instance
    infinitePlaceComplexificationOverfield_baseAlgebra
    (v : InfinitePlace K) :
    Algebra K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  ((infinitePlaceComplexificationOverfieldEmbedding
      (K := K) (L := L) v).comp
    (IsScalarTower.toAlgHom ℚ K L)).toRingHom.toAlgebra

noncomputable instance
    infinitePlaceComplexificationOverfield_baseSmul
    (v : InfinitePlace K) :
    SMul K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield_baseAlgebra
    (K := K) (L := L) v).toSMul

instance
    infinitePlaceComplexificationOverfield_baseRatScalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (((infinitePlaceComplexificationOverfieldEmbedding
        (K := K) (L := L) v).comp
      (IsScalarTower.toAlgHom ℚ K L)).comp_algebraMap).symm

instance
    infinitePlaceComplexificationOverfield_scalarTower
    (v : InfinitePlace K) :
    IsScalarTower K L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    infinitePlaceComplexificationOverfield_finiteDimensional_over_extension
    (v : InfinitePlace K) :
    FiniteDimensional L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  FiniteDimensional.right ℚ L
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

noncomputable def
    rationalComplexificationEmbeddingInInfinitePlaceOverfield
    (v : InfinitePlace K) :
    rationalComplexificationCyclotomicField →ₐ[ℚ]
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v :=
  (IntermediateField.inclusion
      (show
        complexFourthRootField ≤
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v from
        le_sup_right)).comp
    (rationalComplexificationComplexEquiv.toAlgHom)

noncomputable instance
    rationalComplexification_infinitePlaceOverfield_algebra
    (v : InfinitePlace K) :
    Algebra rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (rationalComplexificationEmbeddingInInfinitePlaceOverfield
    (K := K) (L := L) v).toRingHom.toAlgebra

noncomputable instance
    rationalComplexification_infinitePlaceOverfield_smul
    (v : InfinitePlace K) :
    SMul rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (rationalComplexification_infinitePlaceOverfield_algebra
    (K := K) (L := L) v).toSMul

instance
    rationalComplexification_infinitePlaceOverfield_scalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (rationalComplexificationEmbeddingInInfinitePlaceOverfield
      (K := K) (L := L) v).comp_algebraMap.symm

noncomputable def infinitePlaceEmbeddedExtensionField
    (v : InfinitePlace K) :
    IntermediateField K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (IsScalarTower.toAlgHom K L
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)).fieldRange

noncomputable instance
    infinitePlaceEmbeddedExtensionField_isAbelianGalois
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceEmbeddedExtensionField
        (K := K) (L := L) v) :=
  IsAbelianGalois.of_algHom
    (IsScalarTower.toAlgHom K L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).equivFieldRange.symm.toAlgHom

noncomputable def infinitePlaceBaseFourthRootField
    (v : InfinitePlace K) :
    IntermediateField K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IntermediateField.adjoin K
    {z :
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v |
      ∃ n ∈ ({4} : Set ℕ), n ≠ 0 ∧ z ^ n = 1}

noncomputable instance
    infinitePlaceBaseFourthRootField_isCyclotomic
    (v : InfinitePlace K) :
    IsCyclotomicExtension {4} K
      (infinitePlaceBaseFourthRootField
        (K := K) (L := L) v) := by
  apply
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      ({4} : Set ℕ) K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
  intro n hn _hn0
  rw [Set.mem_singleton_iff] at hn
  subst n
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let ζ : C :=
    ⟨Complex.I,
      (show complexFourthRootField ≤ C from le_sup_right)
        (IntermediateField.subset_adjoin
          ℚ
          {z : ℂ |
            ∃ n ∈ ({4} : Set ℕ),
              n ≠ 0 ∧ z ^ n = 1}
          ⟨4, Set.mem_singleton 4, by norm_num,
            by norm_num [pow_succ, Complex.I_sq]⟩)⟩
  refine ⟨ζ, ?_⟩
  apply IsPrimitiveRoot.of_map_of_injective
    (f :=
      (C.val : C →ₐ[ℚ] ℂ))
    (ζ := ζ)
    (k := 4)
  · change IsPrimitiveRoot Complex.I 4
    exact complexI_isPrimitiveRoot_four
  · exact C.val.injective

noncomputable instance
    infinitePlaceBaseFourthRootField_isAbelianGalois
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceBaseFourthRootField
        (K := K) (L := L) v) :=
  IsCyclotomicExtension.isAbelianGalois
    ({4} : Set ℕ) K
    (infinitePlaceBaseFourthRootField
      (K := K) (L := L) v)

omit [FiniteDimensional K L] in
private noncomputable def infinitePlaceRatEmbeddedExtensionField
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  φ.fieldRange.restrict
    (show
      φ.fieldRange ≤
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v from
      le_sup_left)

omit [FiniteDimensional K L] in
private noncomputable def infinitePlaceRatFourthRootField
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  complexFourthRootField.restrict
    (show
      complexFourthRootField ≤
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v from
      le_sup_right)

omit [FiniteDimensional K L] in
private noncomputable def infinitePlaceRatComplexificationFactors
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v ⊔
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v).restrictScalars ℚ

omit [FiniteDimensional K L] in
private theorem infinitePlaceRatEmbeddedExtensionField_le_factors
    (v : InfinitePlace K) :
    infinitePlaceRatEmbeddedExtensionField
          (K := K) (L := L) v ≤
      infinitePlaceRatComplexificationFactors
          (K := K) (L := L) v := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  intro x hx
  have hx' :
      (x : C).1 ∈ φ.fieldRange :=
    (IntermediateField.mem_restrict
      (show φ.fieldRange ≤ C from le_sup_left) x).mp hx
  obtain ⟨y, hy⟩ := hx'
  change (x : C) ∈ A ⊔ B
  apply (show A ≤ A ⊔ B from le_sup_left)
  change
    (x : C) ∈
      (IsScalarTower.toAlgHom K L C).fieldRange
  refine ⟨y, ?_⟩
  apply Subtype.ext
  calc
    ((IsScalarTower.toAlgHom K L C y : C) : ℂ) =
        InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v) y := by
      change
        ((infinitePlaceComplexificationOverfieldEmbedding
            (K := K) (L := L) v y : C) : ℂ) = _
      exact
        infinitePlaceComplexificationOverfieldEmbedding_coe
          (K := K) (L := L) v y
    _ = (x : C).1 := hy

omit [FiniteDimensional K L] in
private theorem infinitePlaceRatFourthRootField_le_factors
    (v : InfinitePlace K) :
    infinitePlaceRatFourthRootField
          (K := K) (L := L) v ≤
      infinitePlaceRatComplexificationFactors
          (K := K) (L := L) v := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  intro x hx
  have hx' :
      (x : C).1 ∈ complexFourthRootField :=
    (IntermediateField.mem_restrict
      (show complexFourthRootField ≤ C from le_sup_right) x).mp hx
  let y : complexFourthRootField := ⟨(x : C).1, hx'⟩
  let i : complexFourthRootField →ₐ[ℚ] C :=
    IntermediateField.inclusion
      (show complexFourthRootField ≤ C from le_sup_right)
  have hy :
      y ∈
        Algebra.adjoin ℚ
          {z : complexFourthRootField |
            ∃ n ∈ ({4} : Set ℕ),
              n ≠ 0 ∧ z ^ n = 1} :=
    IsCyclotomicExtension.adjoin_roots y
  have hiy : i y ∈ B := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      change
        i z ∈
          IntermediateField.adjoin K
            {w : C |
              ∃ n ∈ ({4} : Set ℕ),
                n ≠ 0 ∧ w ^ n = 1}
      apply IntermediateField.subset_adjoin K
      rcases hz with ⟨n, hn, hn0, hz⟩
      exact
        ⟨n, hn, hn0, by
          rw [← map_pow, hz, map_one]⟩
    · intro q
      rw [i.commutes,
        IsScalarTower.algebraMap_apply ℚ K C]
      exact B.algebraMap_mem (algebraMap ℚ K q)
    · intro z w _hz _hw hiz hiw
      exact B.add_mem hiz hiw
    · intro z w _hz _hw hiz hiw
      exact B.mul_mem hiz hiw
  change (x : C) ∈ A ⊔ B
  apply (show B ≤ A ⊔ B from le_sup_right)
  have hiyx : i y = (x : C) := by
    apply Subtype.ext
    rfl
  rw [← hiyx]
  exact hiy

omit [NumberField K] [FiniteDimensional K L] in
private theorem infinitePlaceRatComplexificationFactors_sup
    (v : InfinitePlace K) :
    infinitePlaceRatEmbeddedExtensionField
          (K := K) (L := L) v ⊔
        infinitePlaceRatFourthRootField
          (K := K) (L := L) v =
      ⊤ := by
  apply IntermediateField.lift_injective
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)
  rw [infinitePlaceRatEmbeddedExtensionField,
    infinitePlaceRatFourthRootField,
    IntermediateField.lift_sup,
    IntermediateField.lift_restrict,
    IntermediateField.lift_restrict,
    IntermediateField.lift_top]
  rfl

omit [FiniteDimensional K L] in

theorem infinitePlaceComplexificationFactors_sup
    (v : InfinitePlace K) :
    infinitePlaceEmbeddedExtensionField
          (K := K) (L := L) v ⊔
        infinitePlaceBaseFourthRootField
          (K := K) (L := L) v =
      ⊤ := by
  apply
    (IntermediateField.restrictScalars_eq_top_iff
      (K := ℚ)).mp
  change
    infinitePlaceRatComplexificationFactors
        (K := K) (L := L) v =
      ⊤
  apply top_unique
  rw [← infinitePlaceRatComplexificationFactors_sup
    (K := K) (L := L) v]
  exact sup_le
    (infinitePlaceRatEmbeddedExtensionField_le_factors
      (K := K) (L := L) v)
    (infinitePlaceRatFourthRootField_le_factors
      (K := K) (L := L) v)

noncomputable instance
    infinitePlaceComplexificationOverfield_isAbelianGalois_over_base
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  let : FiniteDimensional K A :=
    (IsScalarTower.toAlgHom K L C).equivFieldRange.toLinearEquiv
      |>.finiteDimensional
  let : FiniteDimensional K B :=
    IsCyclotomicExtension.finiteDimensional
      ({4} : Set ℕ) K B
  let :
      IsAbelianGalois K
        (⊤ : IntermediateField K C) := by
    rw [← infinitePlaceComplexificationFactors_sup
      (K := K) (L := L) v]
    exact
      AlgebraicNumberTheory.isAbelianGalois_sup K A B
  exact
    IsAbelianGalois.of_algHom
      (IntermediateField.topEquiv.symm.toAlgHom :
        C →ₐ[K] (⊤ : IntermediateField K C))

noncomputable instance
    infinitePlaceComplexificationOverfield_isTotallyComplex
    (v : InfinitePlace K) :
    IsTotallyComplex
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  NumberField.isTotallyComplex_of_algebra
    rationalComplexificationCyclotomicField
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

noncomputable def infinitePlaceComplexificationOverfieldComplexPlace
    (v : InfinitePlace K) :
    InfinitePlace
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  InfinitePlace.mk
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v).val.toRingHom

omit [NumberField K] [FiniteDimensional K L] in

theorem infinitePlaceComplexificationOverfield_map_complexConjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v).map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v := by
  rw [infinitePlaceComplexificationOverfield,
    IntermediateField.map_sup,
    complexEmbeddingFieldRange_map_complexConjugation
      (K := K)
      (L := L)
      (φ :=
        InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v))
      (σ :=
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ))
      (hσ :=
        chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
          (K := K) (L := L) v hRamified),
    complexFourthRootField_map_complexConjugation]

noncomputable def ramifiedInfinitePlaceOverfieldConjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    infinitePlaceComplexificationOverfield
          (K := K) (L := L) v ≃ₐ[ℚ]
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v :=
  (IntermediateField.equivMap
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      (Complex.conjAe.restrictScalars ℚ).toAlgHom).trans
    (IntermediateField.equivOfEq
      (infinitePlaceComplexificationOverfield_map_complexConjugation
        (K := K) (L := L) v hRamified))

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem ramifiedInfinitePlaceOverfieldConjugation_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (z :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :
    (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified z : ℂ) =
      star (z : ℂ) := by
  rfl

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem ramifiedInfinitePlaceOverfieldConjugation_sq
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified *
        ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified =
      1 := by
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  change
    (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified z) : ℂ) =
      (z : ℂ)
  simp only [ramifiedInfinitePlaceOverfieldConjugation_apply,
    star_star]

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.NumberFieldComplexification
section
open scoped Classical IsMulCommutative
open AlgebraicNumberTheory NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

noncomputable local instance instanceNumberFieldComplexification1RationalComplexificationCyclotomicField_isAbelianGalois :
    CatalanProofSupport.instanceType (@rationalComplexificationCyclotomicField_isAbelianGalois) := @rationalComplexificationCyclotomicField_isAbelianGalois


public def rationalComplexificationAmbientField :
    IntermediateField ℚ (SeparableClosure ℚ) := by
  letI : Algebra ℚ KummerTheory.rationalCyclotomicField :=
    DivisionRing.toRatAlgebra
  exact IntermediateField.lift rationalComplexificationCyclotomicField

public noncomputable def rationalComplexificationAmbientEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationAmbientField := by
  letI : Algebra ℚ KummerTheory.rationalCyclotomicField :=
    DivisionRing.toRatAlgebra
  exact IntermediateField.liftAlgEquiv
    rationalComplexificationCyclotomicField

variable (F : Type*) [Field F] [NumberField F]

def numberFieldComplexification :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  numberFieldInRationalSeparableClosure F ⊔
    rationalComplexificationAmbientField

noncomputable local instance
    numberFieldComplexificationRationalAlgebra :
    Algebra ℚ (numberFieldComplexification F) :=
  (numberFieldComplexification F).algebra'

noncomputable instance numberFieldComplexification_finiteDimensional :
    FiniteDimensional ℚ (numberFieldComplexification F) := by
  let :
      FiniteDimensional ℚ
        rationalComplexificationAmbientField :=
    rationalComplexificationAmbientEquiv.toLinearEquiv.finiteDimensional
  exact
    IntermediateField.finiteDimensional_sup
      (numberFieldInRationalSeparableClosure F)
      rationalComplexificationAmbientField

noncomputable instance numberFieldComplexification_numberField :
    NumberField (numberFieldComplexification F) :=
  NumberField.of_module_finite ℚ (numberFieldComplexification F)

noncomputable def numberFieldComplexificationEmbedding :
    F →ₐ[ℚ] numberFieldComplexification F :=
  (numberFieldSeparableClosureEmbedding F).codRestrict
    (numberFieldComplexification F).toSubalgebra
    (fun x =>
      (show numberFieldInRationalSeparableClosure F ≤
          numberFieldComplexification F from le_sup_left)
        (show numberFieldSeparableClosureEmbedding F x ∈
            numberFieldInRationalSeparableClosure F from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

noncomputable def rationalComplexificationCompositumEmbedding :
    rationalComplexificationCyclotomicField →ₐ[ℚ]
      numberFieldComplexification F :=
  (IntermediateField.inclusion le_sup_right).comp
    rationalComplexificationAmbientEquiv.toAlgHom

noncomputable instance numberFieldComplexification_algebra :
    Algebra F (numberFieldComplexification F) :=
  (numberFieldComplexificationEmbedding F).toRingHom.toAlgebra

noncomputable instance numberFieldComplexification_smul :
    SMul F (numberFieldComplexification F) :=
  (numberFieldComplexification_algebra F).toSMul

noncomputable instance rationalComplexificationCompositum_algebra :
    Algebra rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  (rationalComplexificationCompositumEmbedding F).toRingHom.toAlgebra

noncomputable instance rationalComplexificationCompositum_smul :
    SMul rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  (rationalComplexificationCompositum_algebra F).toSMul

instance numberFieldComplexification_scalarTower :
    IsScalarTower ℚ F (numberFieldComplexification F) :=
  IsScalarTower.of_algebraMap_eq'
    (numberFieldComplexificationEmbedding F).comp_algebraMap.symm

instance rationalComplexificationCompositum_scalarTower :
    IsScalarTower ℚ rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  IsScalarTower.of_algebraMap_eq'
    (rationalComplexificationCompositumEmbedding F).comp_algebraMap.symm

noncomputable instance
    numberFieldComplexification_finiteDimensional_over_base :
    FiniteDimensional F (numberFieldComplexification F) :=
  FiniteDimensional.right ℚ F (numberFieldComplexification F)

noncomputable def numberFieldComplexificationRestriction :
    Gal(numberFieldComplexification F / F) →*
      Gal(rationalComplexificationCyclotomicField / ℚ) :=
  IntermediateField.restrictRestrictAlgEquivMapHom
    ℚ rationalComplexificationCyclotomicField F
      (numberFieldComplexification F)

public def numberFieldComplexificationBaseLayer :
    IntermediateField ℚ (numberFieldComplexification F) :=
  (numberFieldInRationalSeparableClosure F).restrict
    (show numberFieldInRationalSeparableClosure F ≤
        numberFieldComplexification F from
      le_sup_left)

public def numberFieldComplexificationCyclotomicLayer :
    IntermediateField ℚ (numberFieldComplexification F) :=
  rationalComplexificationAmbientField.restrict
    (show
      rationalComplexificationAmbientField ≤
          numberFieldComplexification F from
      le_sup_right)

noncomputable local instance
    numberFieldComplexificationBaseLayerRationalAlgebra :
    Algebra ℚ (numberFieldComplexificationBaseLayer F) :=
  (numberFieldComplexificationBaseLayer F).algebra'

noncomputable local instance
    numberFieldComplexificationCyclotomicLayerRationalAlgebra :
    Algebra ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer F).algebra'

public noncomputable def numberFieldComplexificationBaseEquiv :
    F ≃ₐ[ℚ] numberFieldComplexificationBaseLayer F :=
  (numberFieldSeparableClosureEmbedding F).equivFieldRange.trans
    (IntermediateField.restrictAlgEquiv le_sup_left)

public noncomputable def numberFieldComplexificationCyclotomicEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      numberFieldComplexificationCyclotomicLayer F :=
  rationalComplexificationAmbientEquiv.trans
    (IntermediateField.restrictAlgEquiv le_sup_right)

noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_isAbelianGalois :
    IsAbelianGalois ℚ
      (numberFieldComplexificationCyclotomicLayer F) :=
  IsAbelianGalois.of_algHom
    (numberFieldComplexificationCyclotomicEquiv F).symm.toAlgHom

noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_isGalois :
    IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer_isAbelianGalois
    F).toIsGalois

noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_normal :
    Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer_isGalois
    F).to_normal

public theorem numberFieldComplexificationLayers_sup :
    numberFieldComplexificationCyclotomicLayer F ⊔
        numberFieldComplexificationBaseLayer F =
      ⊤ := by
  apply IntermediateField.lift_injective
    (numberFieldComplexification F)
  rw [numberFieldComplexificationCyclotomicLayer,
    numberFieldComplexificationBaseLayer,
    IntermediateField.lift_sup,
    IntermediateField.lift_restrict,
    IntermediateField.lift_restrict,
    IntermediateField.lift_top]
  exact sup_comm _ _

public theorem numberFieldComplexificationBaseEquiv_algebraMap
    (x : F) :
    algebraMap F (numberFieldComplexification F) x =
      algebraMap (numberFieldComplexificationBaseLayer F)
        (numberFieldComplexification F)
        (numberFieldComplexificationBaseEquiv F x) := by
  apply Subtype.ext
  rfl

public noncomputable def numberFieldComplexificationChangeBase :
    Gal(numberFieldComplexification F / F) →*
      Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) where
  toFun σ :=
    { σ.toRingEquiv with
      commutes' := by
        intro y
        have hy :
            algebraMap F (numberFieldComplexification F)
                ((numberFieldComplexificationBaseEquiv F).symm y) =
              algebraMap (numberFieldComplexificationBaseLayer F)
                (numberFieldComplexification F) y := by
          have hy' :=
            numberFieldComplexificationBaseEquiv_algebraMap F
              ((numberFieldComplexificationBaseEquiv F).symm y)
          rw [(numberFieldComplexificationBaseEquiv F).apply_symm_apply]
            at hy'
          exact hy'
        rw [← hy]
        change
          σ (algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y)) =
            algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y)
        exact σ.commutes _ }
  map_one' := rfl
  map_mul' _ _ := rfl

public theorem numberFieldComplexificationChangeBase_injective :
    Function.Injective (numberFieldComplexificationChangeBase F) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro x
  exact congrArg
    (fun f :
      Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) => f x)
    hστ

public noncomputable def numberFieldComplexificationLayerRestriction :
    Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) →*
      Gal(numberFieldComplexificationCyclotomicLayer F / ℚ) := by
  letI : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  letI : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ (numberFieldComplexificationCyclotomicLayer F)
        (numberFieldComplexificationBaseLayer F)
        (numberFieldComplexification F)

public theorem numberFieldComplexificationLayerRestriction_injective :
    Function.Injective
      (numberFieldComplexificationLayerRestriction F) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom_injective
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationLayers_sup F)

public noncomputable def numberFieldComplexificationTransportCyclotomic :
    Gal(rationalComplexificationCyclotomicField / ℚ) →*
      Gal(numberFieldComplexificationCyclotomicLayer F / ℚ) :=
  (AlgEquiv.autCongr
    (numberFieldComplexificationCyclotomicEquiv F)).toMonoidHom

public theorem numberFieldComplexificationRestriction_commutes
    (σ : Gal(numberFieldComplexification F / F)) :
    numberFieldComplexificationTransportCyclotomic F
        (numberFieldComplexificationRestriction F σ) =
      numberFieldComplexificationLayerRestriction F
        (numberFieldComplexificationChangeBase F σ) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (numberFieldComplexificationCyclotomicEquiv F).surjective x
  apply Subtype.ext
  have hraw :
      (numberFieldComplexificationCyclotomicEquiv F
          (numberFieldComplexificationRestriction F σ y) :
        numberFieldComplexification F) =
        σ (numberFieldComplexificationCyclotomicEquiv F y :
          numberFieldComplexification F) := by
    change
      algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F)
          (numberFieldComplexificationRestriction F σ y) =
        σ (algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F) y)
    change
      algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F)
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ
              (numberFieldComplexification F) σ)
            rationalComplexificationCyclotomicField) y) =
        (MulSemiringAction.toAlgEquiv ℚ
          (numberFieldComplexification F) σ)
          (algebraMap rationalComplexificationCyclotomicField
            (numberFieldComplexification F) y)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ
          (numberFieldComplexification F) σ)
        rationalComplexificationCyclotomicField y
  have hrestrict :
      (numberFieldComplexificationLayerRestriction F
          (numberFieldComplexificationChangeBase F σ)
          (numberFieldComplexificationCyclotomicEquiv F y) :
        numberFieldComplexification F) =
        numberFieldComplexificationChangeBase F σ
          (numberFieldComplexificationCyclotomicEquiv F y :
            numberFieldComplexification F) :=
    IntermediateField.restrictRestrictAlgEquivMapHom_apply
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationChangeBase F σ)
      (numberFieldComplexificationCyclotomicEquiv F y)
  calc
    (numberFieldComplexificationTransportCyclotomic F
        (numberFieldComplexificationRestriction F σ)
        (numberFieldComplexificationCyclotomicEquiv F y) :
      numberFieldComplexification F) =
        (numberFieldComplexificationCyclotomicEquiv F
          (numberFieldComplexificationRestriction F σ y) :
            numberFieldComplexification F) := by
      change
        (((numberFieldComplexificationCyclotomicEquiv F).symm.trans
          ((numberFieldComplexificationRestriction F σ).trans
            (numberFieldComplexificationCyclotomicEquiv F)))
            (numberFieldComplexificationCyclotomicEquiv F y) :
          numberFieldComplexification F) = _
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    _ = σ (numberFieldComplexificationCyclotomicEquiv F y :
        numberFieldComplexification F) := hraw
    _ = numberFieldComplexificationChangeBase F σ
        (numberFieldComplexificationCyclotomicEquiv F y :
          numberFieldComplexification F) := rfl
    _ = (numberFieldComplexificationLayerRestriction F
        (numberFieldComplexificationChangeBase F σ)
        (numberFieldComplexificationCyclotomicEquiv F y) :
          numberFieldComplexification F) := hrestrict.symm

theorem numberFieldComplexificationRestriction_injective :
    Function.Injective (numberFieldComplexificationRestriction F) := by
  intro σ τ hστ
  apply numberFieldComplexificationChangeBase_injective F
  apply numberFieldComplexificationLayerRestriction_injective F
  rw [← numberFieldComplexificationRestriction_commutes F σ,
    ← numberFieldComplexificationRestriction_commutes F τ, hστ]

noncomputable instance numberFieldComplexification_isAbelianGalois :
    IsAbelianGalois F (numberFieldComplexification F) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : IsGalois (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexification F) :=
    IsGalois.sup_right
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationLayers_sup F)
  let : IsGalois F (numberFieldComplexification F) :=
    IsGalois.of_equiv_equiv
      (F := numberFieldComplexificationBaseLayer F)
      (E := numberFieldComplexification F)
      (M := F) (N := numberFieldComplexification F)
      (f :=
        (numberFieldComplexificationBaseEquiv F).symm.toRingEquiv)
      (g := RingEquiv.refl (numberFieldComplexification F))
      (by
        apply RingHom.ext
        intro y
        change
          algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y) =
            algebraMap (numberFieldComplexificationBaseLayer F)
              (numberFieldComplexification F) y
        calc
          algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y) =
              algebraMap (numberFieldComplexificationBaseLayer F)
                (numberFieldComplexification F)
                (numberFieldComplexificationBaseEquiv F
                  ((numberFieldComplexificationBaseEquiv F).symm y)) :=
            numberFieldComplexificationBaseEquiv_algebraMap F _
          _ = algebraMap (numberFieldComplexificationBaseLayer F)
              (numberFieldComplexification F) y := by
            rw [(numberFieldComplexificationBaseEquiv F).apply_symm_apply])
  exact
    { is_comm.comm := fun σ τ => by
        apply numberFieldComplexificationRestriction_injective F
        calc
          numberFieldComplexificationRestriction F (σ * τ) =
              numberFieldComplexificationRestriction F σ *
                numberFieldComplexificationRestriction F τ :=
            map_mul (numberFieldComplexificationRestriction F) σ τ
          _ =
              numberFieldComplexificationRestriction F τ *
                numberFieldComplexificationRestriction F σ :=
            IsMulCommutative.is_comm.comm _ _
          _ = numberFieldComplexificationRestriction F (τ * σ) :=
            (map_mul (numberFieldComplexificationRestriction F) τ σ).symm }

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.CyclotomicAway
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma cyclotomic_inertia_trivial_away
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (ell : ℕ) [Fact ell.Prime] [IsCyclotomicExtension {ell} F L]
    (P : HeightOneSpectrum (𝓞 L)) (haway : (ell : 𝓞 L) ∉ P.asIdeal) :
    A3.InertiaTrivial F L P.asIdeal := by
  let instNeZeroEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  let z : L := IsCyclotomicExtension.zeta ell F L
  have hz : IsPrimitiveRoot z ell := IsCyclotomicExtension.zeta_spec ell F L
  let zO : 𝓞 L := hz.toInteger
  have hzO : IsPrimitiveRoot zO ell := hz.toInteger_isPrimitiveRoot
  let Q := 𝓞 L ⧸ P.asIdeal
  let red : (𝓞 L) →+* Q := Ideal.Quotient.mk P.asIdeal
  have hellbar : (ell : Q) ≠ 0 := by
    intro hzero
    apply haway
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red (ell : 𝓞 L) = 0
    simpa only [map_natCast] using hzero
  have hbarne : red zO ≠ 1 := by
    intro hred
    have hsum : (Finset.range ell).sum (fun i => zO ^ i) = 0 := by
      have h := geom_sum_mul zO ell
      rw [hzO.pow_eq_one, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (hzO.ne_one (Fact.out : ell.Prime).one_lt))
    have h := congrArg red hsum
    have hzero : (ell : Q) = 0 := by
      simpa only [map_sum, map_pow, hred, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h
    exact hellbar hzero
  have hbarpow : (red zO) ^ ell = 1 := by
    rw [← map_pow, hzO.pow_eq_one, map_one]
  have hbar : IsPrimitiveRoot (red zO) ell := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (Fact.out : ell.Prime)
    · exact (Polynomial.mem_nthRootsFinset (Fact.out : ell.Prime).pos (1 : Q)).mpr hbarpow
    · exact hbarne
  intro σ hσP hσdiff
  have hsrootpow : (σ z) ^ ell = 1 := by
    rw [← map_pow, hz.pow_eq_one, map_one]
  obtain ⟨a, ha, hpow⟩ := hz.eq_pow_of_pow_eq_one hsrootpow
  have hIntPow : A3.integralAut σ zO = zO ^ a := by
    apply RingOfIntegers.coe_injective
    change σ (zO : L) = (zO : L) ^ a
    dsimp only [zO]
    calc
      σ (hz.toInteger : L) = σ z := congrArg σ hz.coe_toInteger
      _ = z ^ a := hpow.symm
      _ = (hz.toInteger : L) ^ a := congrArg (fun x : L => x ^ a) hz.coe_toInteger.symm
  have hbarσ : red (A3.integralAut σ zO) = red zO := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    exact hσdiff zO
  rw [hIntPow] at hbarσ
  have haone : a = 1 := hbar.pow_inj ha (Fact.out : ell.Prime).one_lt (by simpa using hbarσ)
  have hrootfix : σ z = z := by
    rw [← hpow, haone, pow_one]
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {ell} F L
  intro n hn hn0
  simp only [Set.mem_singleton_iff] at hn
  subst n
  exact ⟨z, hz, by simpa using hrootfix⟩

lemma cyclotomic_isUnramifiedAt_away
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (ell : ℕ) [Fact ell.Prime] [IsCyclotomicExtension {ell} F L]
    (P : HeightOneSpectrum (𝓞 L)) (haway : (ell : 𝓞 L) ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal := by
  let instGalois : IsGalois F L := IsCyclotomicExtension.isGalois {ell} F L
  exact (A3.inertiaTrivial_iff_isUnramifiedAt F L P.asIdeal P.ne_bot).mp
    (cyclotomic_inertia_trivial_away F L ell P haway)

end Catalan.Thaine
end
end

