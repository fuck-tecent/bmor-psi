import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate.ExplicitFormula

/-!
# Split Primes in Galois Number Fields

Derives the uniform split-prime counting estimate for Galois number fields `K / ℚ`
from the explicit-formula Chebyshev `ψ_K(X)` estimate in `ExplicitFormula.lean`.

Main steps:
1. Higher prime-power tail: `0 ≤ ψ_K(X) - θ_K(X) ≤ n * √X * log X`.
2. Galois constancy: for `[IsGalois ℚ K]`, all primes `v ∈ pPlaces K p` share equal
   ramification index `e` and inertia degree `f`, with `g * e * f = n`.
3. Splitting characterization: `split K p ↔ ∀ v ∈ pPlaces K p, v.e = 1 ∧ v.f = 1`.
4. Ramified primes bound via the different ideal:
   `∑_{p ramified} n * log p ≤ 2 * log |discr K|`.
5. Cancellation of the main term against `ℚ` and discrete Abel summation by parts.
-/

open scoped BigOperators NumberField Classical
open Finset NumberField OAI.NumberTheory.Transcendence.Arith ArithmeticFunction

namespace Beal55Split

/-- Rational primes up to `X`. -/
def primesUpTo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter Nat.Prime

/-- Split-prime predicate matching the frozen target statement. -/
def isSplitPrime (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ J : Fin (Module.finrank ℚ K) → Ideal (𝓞 K),
    Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p

/-- Ramified-prime predicate: some prime above `p` has ramification index `≥ 2`. -/
def isRamifiedPrime (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ v ∈ pPlaces K p, 2 ≤ v.e

/-- Chebyshev `ψ_K(X) = ∑_{m ≤ X} Λ_K(m)`. -/
noncomputable def psiK (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m

/-- Chebyshev `θ_K(X) = ∑_{p ≤ X} Λ_K(p)`. -/
noncomputable def thetaK (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo X, idealVonMangoldt K p

/-- Split-prime Chebyshev sum `θ_split(K, X) = ∑_{p ≤ X, p splits in K} log p`. -/
noncomputable def thetaSplit (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ∑ p ∈ (primesUpTo X).filter (isSplitPrime K), Real.log (p : ℝ)

section HigherPowers

/-- Non-prime prime-power sum of classical von Mangoldt is bounded by `√X * log X`. -/
lemma sum_vonMangoldt_not_prime_le (X : ℕ) (hX : 2 ≤ X) :
    ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime), Λ m ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  let A : Finset ℕ := (Finset.range (X + 1)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have hfilter : ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime), Λ m =
      ∑ m ∈ A, Λ m := by
    rw [← Finset.sum_subset (s₁ := A)]
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hm'.1, hm'.2.2⟩
    · intro m hm hnotA
      have hm' := Finset.mem_filter.mp hm
      have hnotpp : ¬ IsPrimePow m := fun hpp => hnotA (Finset.mem_filter.mpr ⟨hm'.1, hpp, hm'.2⟩)
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hfilter]
  let P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt X)).filter Nat.Prime
  have hmaps : ∀ m ∈ A, m.minFac ∈ P := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm_le : m ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'.1)
    have hpp : IsPrimePow m := hm'.2.1
    have hnotp : ¬ m.Prime := hm'.2.2
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hqp : q.Prime := Nat.prime_iff.mpr hq
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hnotp
      exact hnotp hqp
    have hmf : (q ^ k).minFac = q := by
      have h1 : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
      exact (Nat.prime_dvd_prime_iff_eq h1 hqp).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
    rw [hmf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, ?_⟩, hqp⟩
    rw [Nat.le_sqrt]
    calc
      q * q = q ^ 2 := (sq q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right hqp.pos hk2
      _ ≤ X := hm_le
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) hmaps]
  have hfiber_le : ∀ p ∈ P, ∑ m ∈ A.filter (fun m => m.minFac = p), Λ m ≤ Real.log (X : ℝ) := by
    intro p hpP
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    let F := A.filter (fun m => m.minFac = p)
    have hterm : ∀ m ∈ F, Λ m = Real.log (p : ℝ) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hpp : IsPrimePow m := (Finset.mem_filter.mp hm'.1).2.1
      simp [ArithmeticFunction.vonMangoldt_apply, hpp, hm'.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : F.card ≤ Nat.log p X := by
      have hinj : Set.InjOn (fun m => m.factorization p) (F : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Finset.mem_filter.mp hm₁
        have h2 := Finset.mem_filter.mp hm₂
        have hpp1 : IsPrimePow m₁ := (Finset.mem_filter.mp h1.1).2.1
        have hpp2 : IsPrimePow m₂ := (Finset.mem_filter.mp h2.1).2.1
        have hpow : ∀ m : ℕ, IsPrimePow m → m.minFac = p → m = p ^ (m.factorization p) := by
          intro m hpp hmf
          obtain ⟨q, k, hq, hk, rfl⟩ := hpp
          have hqp : q.Prime := Nat.prime_iff.mpr hq
          have hqmf : (q ^ k).minFac = q := by
            have h1' : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
            exact (Nat.prime_dvd_prime_iff_eq h1' hqp).mp (h1'.dvd_of_dvd_pow (Nat.minFac_dvd _))
          have hqp_eq : q = p := hqmf.symm.trans hmf
          subst hqp_eq
          simp [hqp.factorization_self]
        dsimp only at heq
        rw [hpow m₁ hpp1 h1.2, hpow m₂ hpp2 h2.2, heq]
      have hmaps_exp : Set.MapsTo (fun m => m.factorization p) (F : Set ℕ)
          ((Finset.Icc 1 (Nat.log p X) : Finset ℕ) : Set ℕ) := by
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hA := Finset.mem_filter.mp hm'.1
        have hm_le : m ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA.1)
        obtain ⟨q, k, hq, hk, rfl⟩ := hA.2.1
        have hqp : q.Prime := Nat.prime_iff.mpr hq
        have hqmf : (q ^ k).minFac = q := by
          have h1' : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
          exact (Nat.prime_dvd_prime_iff_eq h1' hqp).mp (h1'.dvd_of_dvd_pow (Nat.minFac_dvd _))
        have hqp_eq : q = p := hqmf.symm.trans hm'.2
        subst hqp_eq
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hfac : (q ^ k).factorization q = k := by simp [hqp.factorization_self]
        dsimp only
        rw [hfac]
        exact ⟨by omega, Nat.le_log_of_pow_le hqp.one_lt hm_le⟩
      calc
        F.card ≤ (Finset.Icc 1 (Nat.log p X)).card := Finset.card_le_card_of_injOn _ hmaps_exp hinj
        _ = Nat.log p X := by simp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hpow_le : (p ^ (Nat.log p X) : ℕ) ≤ X := Nat.pow_log_le_self p (by omega)
    calc
      (F.card : ℝ) * Real.log (p : ℝ) ≤ (Nat.log p X : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nn
      _ = Real.log (((p ^ (Nat.log p X) : ℕ) : ℝ)) := by rw [Nat.cast_pow, Real.log_pow]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) (by exact_mod_cast hpow_le)
  have hP_card : (P.card : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hsub : P ⊆ Finset.Icc 1 (Nat.sqrt X) := fun p hp => by
      have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩
    have hc : P.card ≤ Nat.sqrt X := (Finset.card_le_card hsub).trans (by simp)
    have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le X
    exact (by exact_mod_cast hc : (P.card : ℝ) ≤ Nat.sqrt X).trans hsq
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  calc
    ∑ p ∈ P, ∑ m ∈ A.filter (fun m => m.minFac = p), Λ m
      ≤ ∑ _p ∈ P, Real.log (X : ℝ) := Finset.sum_le_sum hfiber_le
    _ = (P.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hP_card hlogX_nn

/-- `θ_K(X) ≤ ψ_K(X)` for all `X`. -/
lemma thetaK_le_psiK (K : Type) [Field K] [NumberField K] (X : ℕ) :
    thetaK K X ≤ psiK K X := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => idealVonMangoldt_nonneg K m
  intro p hp
  have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp'.2)

/-- Higher-power error: `ψ_K(X) - θ_K(X) ≤ n * √X * log X` for `X ≥ 2`. -/
lemma psiK_sub_thetaK_le (K : Type) [Field K] [NumberField K] (X : ℕ) (hX : 2 ≤ X) :
    psiK K X - thetaK K X ≤ (Module.finrank ℚ K : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hprimes_eq : primesUpTo X = (Finset.range (X + 1)).filter Nat.Prime := by
    ext m
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_of_le hle, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  have hsplit : psiK K X = thetaK K X +
      ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime), idealVonMangoldt K m := by
    unfold psiK thetaK
    rw [hprimes_eq, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, add_sub_cancel_left]
  calc
    ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime), idealVonMangoldt K m
      ≤ ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime),
          (Module.finrank ℚ K : ℝ) * Λ m :=
        Finset.sum_le_sum fun m _ => idealVonMangoldt_le_finrank_mul_vonMangoldt K m
    _ = (Module.finrank ℚ K : ℝ) *
          ∑ m ∈ (Finset.range (X + 1)).filter (fun m => ¬ m.Prime), Λ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (Module.finrank ℚ K : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_prime_le X hX) (Nat.cast_nonneg _)
    _ = (Module.finrank ℚ K : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

end HigherPowers

section GaloisSplitting

variable (K : Type) [Field K] [NumberField K]

/-- Evaluation of `idealVonMangoldt K p` at a rational prime `p`. -/
lemma idealVonMangoldt_prime {p : ℕ} (hp : p.Prime) :
    idealVonMangoldt K p = ∑ v ∈ pPlaces K p, if v.f = 1 then Real.log (p : ℝ) else 0 := by
  unfold idealVonMangoldt
  simp only [hp.isPrimePow, ↓reduceIte, hp.minFac_eq, hp.factorization_self]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hf : v.f = 1
  · simp [hf]
  · have hnd : ¬ v.f ∣ 1 := fun h => hf (Nat.dvd_one.mp h)
    simp [hf, hnd]

/-- For a Galois extension `K / ℚ`, all primes above `p` have the same `e` and `f`. -/
lemma isGalois_e_f_eq [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    {v₁ v₂ : FinPlace K} (hv₁ : v₁ ∈ pPlaces K p) (hv₂ : v₂ ∈ pPlaces K p) :
    v₁.e = v₂.e ∧ v₁.f = v₂.f := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpi.irreducible
  have : v₁.asIdeal.IsPrime := v₁.isPrime
  have : v₂.asIdeal.IsPrime := v₂.isPrime
  have : v₁.asIdeal.LiesOver pI := ⟨by rw [v₁.under_int, mem_pPlaces.mp hv₁]⟩
  have : v₂.asIdeal.LiesOver pI := ⟨by rw [v₂.under_int, mem_pPlaces.mp hv₂]⟩
  let : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[ℚ] K) ℤ (𝓞 K) ℚ K
  exact ⟨Ideal.ramificationIdx_eq_of_isGaloisGroup pI v₁.asIdeal v₂.asIdeal (K ≃ₐ[ℚ] K),
    Ideal.inertiaDeg_eq_of_isGaloisGroup pI v₁.asIdeal v₂.asIdeal (K ≃ₐ[ℚ] K)⟩

/-- In a Galois extension `K / ℚ`, `g * (e * f) = n` for any `v₀ ∈ pPlaces K p`. -/
lemma card_pPlaces_mul_e_mul_f [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    {v₀ : FinPlace K} (hv₀ : v₀ ∈ pPlaces K p) :
    (pPlaces K p).card * (v₀.e * v₀.f) = Module.finrank ℚ K := by
  have hsum := sum_pPlaces_e_mul_f K p hp
  have hconst : ∑ v ∈ pPlaces K p, v.e * v.f = ∑ _v ∈ pPlaces K p, (v₀.e * v₀.f) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨he, hf⟩ := isGalois_e_f_eq K hp hv hv₀
    rw [he, hf]
  rw [hconst, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- Characterization of split primes in a Galois number field:
`isSplitPrime K p ↔ ∀ v ∈ pPlaces K p, v.e = 1 ∧ v.f = 1`. -/
lemma isSplitPrime_iff_forall_e_f_one [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    isSplitPrime K p ↔ ∀ v ∈ pPlaces K p, v.e = 1 ∧ v.f = 1 := by
  let n := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨J, hJinj, hJprop⟩
    have hJne : ∀ i : Fin n, J i ≠ ⊥ := fun i hbot => by
      have h0 : (J i).absNorm = 0 := by rw [hbot, ← Ideal.zero_eq_bot]; exact ZeroHomClass.map_zero Ideal.absNorm
      exact hp.ne_zero ((hJprop i).2.symm.trans h0)
    let toPlace : Fin n → FinPlace K := fun i => ⟨J i, (hJprop i).1, hJne i⟩
    have hto_mem : ∀ i : Fin n, toPlace i ∈ pPlaces K p := fun i => by
      rw [mem_pPlaces]
      have habs : (toPlace i).resPrime.val ^ (toPlace i).f = p := by
        rw [← (toPlace i).absNorm_eq]
        exact (hJprop i).2
      have hdvd : (toPlace i).resPrime.val ∣ p := by
        rw [← habs]
        exact dvd_pow_self _ (FinPlace.f_pos _).ne'
      exact (Nat.prime_dvd_prime_iff_eq (toPlace i).resPrime.prop hp).mp hdvd
    have hto_inj : Function.Injective toPlace := fun i₁ i₂ h =>
      hJinj (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)
    have hcard_ge : n ≤ (pPlaces K p).card := by
      have hcard_fin : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
      rw [← hcard_fin]
      exact Finset.card_le_card_of_injOn toPlace (fun i _ => Finset.mem_coe.mpr (hto_mem i))
        (fun i₁ _ i₂ _ h => hto_inj h)
    intro v hv
    have hprod := card_pPlaces_mul_e_mul_f K hp hv
    have hef_pos : 1 ≤ v.e * v.f := Nat.mul_pos v.e_pos v.f_pos
    have hef_eq1 : v.e * v.f = 1 := by
      by_contra hne
      have hge2 : 2 ≤ v.e * v.f := by omega
      have : n * 2 ≤ (pPlaces K p).card * (v.e * v.f) := Nat.mul_le_mul hcard_ge hge2
      omega
    exact mul_eq_one.mp hef_eq1
  · intro hall
    obtain ⟨v₀, hv₀⟩ := pPlaces_nonempty K p
    have hprod := card_pPlaces_mul_e_mul_f K hp hv₀
    obtain ⟨he0, hf0⟩ := hall v₀ hv₀
    have hcard : (pPlaces K p).card = n := by simpa [he0, hf0] using hprod
    let eFin : pPlaces K p ≃ Fin n := (pPlaces K p).equivFinOfCardEq hcard
    refine ⟨fun i => (eFin.symm i).1.asIdeal, ?_, fun i => ?_⟩
    · intro i₁ i₂ h
      have hv_eq : (eFin.symm i₁).1 = (eFin.symm i₂).1 := IsDedekindDomain.HeightOneSpectrum.ext h
      exact eFin.symm.injective (Subtype.ext hv_eq)
    · refine ⟨(eFin.symm i).1.isPrime, ?_⟩
      have hv_mem : (eFin.symm i).1 ∈ pPlaces K p := (eFin.symm i).2
      have hres : (eFin.symm i).1.resPrime.val = p := mem_pPlaces.mp hv_mem
      have hf1 : (eFin.symm i).1.f = 1 := (hall _ hv_mem).2
      rw [(eFin.symm i).1.absNorm_eq, hres, hf1, pow_one]

/-- Value of `idealVonMangoldt K p` on split vs unramified non-split primes in a Galois field. -/
lemma idealVonMangoldt_prime_of_isSplit [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hs : isSplitPrime K p) :
    idealVonMangoldt K p = (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hall := (isSplitPrime_iff_forall_e_f_one K hp).mp hs
  obtain ⟨v₀, hv₀⟩ := pPlaces_nonempty K p
  have hprod := card_pPlaces_mul_e_mul_f K hp hv₀
  obtain ⟨he0, hf0⟩ := hall v₀ hv₀
  have hcard : (pPlaces K p).card = Module.finrank ℚ K := by simpa [he0, hf0] using hprod
  rw [idealVonMangoldt_prime K hp]
  have hsum : ∑ v ∈ pPlaces K p, (if v.f = 1 then Real.log (p : ℝ) else 0) =
      ∑ _v ∈ pPlaces K p, Real.log (p : ℝ) :=
    Finset.sum_congr rfl fun v hv => by simp [(hall v hv).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Unramified non-split primes contribute `0` to `idealVonMangoldt K p`. -/
lemma idealVonMangoldt_prime_of_unramified_not_split [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hns : ¬ isSplitPrime K p) (hnr : ¬ isRamifiedPrime K p) :
    idealVonMangoldt K p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have he1 : ∀ v ∈ pPlaces K p, v.e = 1 := fun v hv => by
    have hlt : v.e < 2 := by
      by_contra hge
      exact hnr ⟨v, hv, not_lt.mp hge⟩
    have hpos := v.e_pos
    omega
  have hf_ne1 : ∀ v ∈ pPlaces K p, v.f ≠ 1 := fun v hv hf1 => by
    apply hns
    rw [isSplitPrime_iff_forall_e_f_one K hp]
    intro w hw
    exact ⟨he1 w hw, (isGalois_e_f_eq K hp hw hv).2.trans hf1⟩
  rw [idealVonMangoldt_prime K hp]
  refine Finset.sum_eq_zero fun v hv => by simp [hf_ne1 v hv]

/-- Different-ideal bound on ramified primes:
`∑_{p ≤ X, p ramified} n * log p ≤ 2 * log |discr K|`. -/
lemma sum_ramified_log_le_two_log_discr [IsGalois ℚ K] (X : ℕ) :
    ∑ p ∈ (primesUpTo X).filter (isRamifiedPrime K),
      (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.log |(NumberField.discr K : ℝ)| := by
  let R := (primesUpTo X).filter (isRamifiedPrime K)
  let V : Finset (FinPlace K) := R.biUnion (fun p => pPlaces K p)
  have hram_v : ∀ v ∈ V, 2 ≤ v.e ∧ v.resPrime.val ∈ R := by
    intro v hv
    obtain ⟨p, hpR, hvp⟩ := Finset.mem_biUnion.mp hv
    have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
    have hres : v.resPrime.val = p := mem_pPlaces.mp hvp
    obtain ⟨v₀, hv₀, he₀⟩ := (Finset.mem_filter.mp hpR).2
    have he_eq : v.e = v₀.e := (isGalois_e_f_eq K hp hvp hv₀).1
    exact ⟨by omega, hres.symm ▸ hpR⟩
  -- Each ramified prime ideal `v` satisfies `v^(v.e - 1) ∣ differentIdeal ℤ (𝓞 K)`.
  have hdvd_each : ∀ v ∈ V, v.asIdeal ^ (v.e - 1) ∣ differentIdeal ℤ (𝓞 K) := by
    intro v hv
    have hp : v.resPrime.val.Prime := v.resPrime.prop
    have hpi : Prime (v.resPrime.val : ℤ) := Nat.prime_iff_prime_int.mp hp
    let pI : Ideal ℤ := Ideal.span {(v.resPrime.val : ℤ)}
    have hpI_ne : pI ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨(v.resPrime.val : ℤ), Ideal.subset_span (Set.mem_singleton _), by exact_mod_cast hp.ne_zero⟩
    have : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpi.irreducible
    have hmap_ne : pI.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hpI_ne
    have he_mult : v.e = multiplicity v.asIdeal (pI.map (algebraMap ℤ (𝓞 K))) := by
      rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
        v.under_int]
      exact v.under_int.symm ▸ hmap_ne
    have hpow_dvd : v.asIdeal ^ v.e ∣ pI.map (algebraMap ℤ (𝓞 K)) := by
      rw [he_mult]
      exact pow_multiplicity_dvd _ _
    exact pow_sub_one_dvd_differentIdeal ℤ v.asIdeal v.e hpI_ne hpow_dvd
  -- Pairwise coprimality of distinct prime powers gives product divisibility.
  have hprod_dvd : (∏ v ∈ V, v.asIdeal ^ (v.e - 1)) ∣ differentIdeal ℤ (𝓞 K) := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro v₁ _ v₂ _ hne
    have hine : v₁.asIdeal ≠ v₂.asIdeal := fun h => hne (IsDedekindDomain.HeightOneSpectrum.ext h)
    have hcop : IsCoprime v₁.asIdeal v₂.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (v₁.isMaximal.coprime_of_ne v₂.isMaximal hine)
    exact (hcop.pow_left).pow_right
  -- Take `Ideal.absNorm` and use `absNorm_differentIdeal`.
  have hnorm_dvd : (∏ v ∈ V, v.asIdeal.absNorm ^ (v.e - 1)) ∣ (NumberField.discr K).natAbs := by
    have h1 := map_dvd Ideal.absNorm hprod_dvd
    rw [map_prod, NumberField.absNorm_differentIdeal K (𝓞 K)] at h1
    simpa only [map_pow] using h1
  -- Square and compare with `∏_{p ∈ R} p ^ n`.
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) (fun p => pPlaces K p) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    exact (mem_pPlaces.mp hv₁).symm.trans (mem_pPlaces.mp hv₂)
  have hpn_dvd : (∏ p ∈ R, p ^ (Module.finrank ℚ K)) ∣ (NumberField.discr K).natAbs ^ 2 := by
    have hsq_dvd : (∏ v ∈ V, (v.asIdeal.absNorm ^ (v.e - 1)) ^ 2) ∣ (NumberField.discr K).natAbs ^ 2 := by
      rw [Finset.prod_pow]
      exact pow_dvd_pow_of_dvd hnorm_dvd 2
    have hvef_dvd : (∏ v ∈ V, v.resPrime.val ^ (v.e * v.f)) ∣
        ∏ v ∈ V, (v.asIdeal.absNorm ^ (v.e - 1)) ^ 2 := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun v hv => ?_
      rw [v.absNorm_eq, ← pow_mul, ← pow_mul]
      have he2 : 2 ≤ v.e := (hram_v v hv).1
      have hexp : v.e * v.f ≤ v.f * ((v.e - 1) * 2) := by
        have h2e : v.e ≤ (v.e - 1) * 2 := by omega
        calc
          v.e * v.f ≤ ((v.e - 1) * 2) * v.f := Nat.mul_le_mul_right v.f h2e
          _ = v.f * ((v.e - 1) * 2) := by ring
      exact pow_dvd_pow _ hexp
    have hregrp : ∏ v ∈ V, v.resPrime.val ^ (v.e * v.f) = ∏ p ∈ R, p ^ (Module.finrank ℚ K) := by
      dsimp only [V]
      rw [Finset.prod_biUnion hdisj]
      refine Finset.prod_congr rfl fun p hpR => ?_
      have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
      have hterm : ∏ v ∈ pPlaces K p, v.resPrime.val ^ (v.e * v.f) =
          ∏ v ∈ pPlaces K p, p ^ (v.e * v.f) :=
        Finset.prod_congr rfl fun v hv => by rw [mem_pPlaces.mp hv]
      rw [hterm, Finset.prod_pow_eq_pow_sum, sum_pPlaces_e_mul_f K p hp]
    rw [← hregrp]
    exact hvef_dvd.trans hsq_dvd
  have hdiscr_pos : 0 < (NumberField.discr K).natAbs ^ 2 :=
    pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) 2
  have hle_nat : (∏ p ∈ R, p ^ (Module.finrank ℚ K)) ≤ (NumberField.discr K).natAbs ^ 2 :=
    Nat.le_of_dvd hdiscr_pos hpn_dvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ R, p ^ (Module.finrank ℚ K) : ℕ) : ℝ) := by
    have hnat : 0 < ∏ p ∈ R, p ^ (Module.finrank ℚ K) :=
      Finset.prod_pos fun p hpR => by
        have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp (show p ∈ (primesUpTo X).filter (isRamifiedPrime K) from hpR)).1).2
        exact pow_pos hp.pos _
    exact_mod_cast hnat
  have hlog_le : Real.log (((∏ p ∈ R, p ^ (Module.finrank ℚ K) : ℕ) : ℝ)) ≤
      Real.log ((((NumberField.discr K).natAbs ^ 2 : ℕ) : ℝ)) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hle_nat)
  have hlhs : Real.log (((∏ p ∈ R, p ^ (Module.finrank ℚ K) : ℕ) : ℝ)) =
      ∑ p ∈ R, (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hpR => by
      have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
      exact_mod_cast (pow_pos hp.pos _).ne']
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  have hrhs : Real.log ((((NumberField.discr K).natAbs ^ 2 : ℕ) : ℝ)) =
      2 * Real.log |(NumberField.discr K : ℝ)| := by
    have hD_eq : (((NumberField.discr K).natAbs : ℕ) : ℝ) = |(NumberField.discr K : ℝ)| := by
      rcases Int.natAbs_eq (NumberField.discr K) with h | h
      · conv_rhs => rw [h]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_rhs => rw [h]
        rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [Nat.cast_pow, Real.log_pow, hD_eq]
    norm_num
  rw [← hlhs, ← hrhs]
  exact hlog_le

/-- Comparison between `θ_K(X)` and `n * θ_split(K, X)` for Galois `K / ℚ`. -/
lemma abs_thetaK_sub_finrank_mul_thetaSplit_le [IsGalois ℚ K] (X : ℕ) :
    |thetaK K X - (Module.finrank ℚ K : ℝ) * thetaSplit K X| ≤
      2 * Real.log |(NumberField.discr K : ℝ)| := by
  have hdiff : thetaK K X - (Module.finrank ℚ K : ℝ) * thetaSplit K X =
      ∑ p ∈ primesUpTo X,
        (idealVonMangoldt K p - if isSplitPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0) := by
    unfold thetaK thetaSplit
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hterm_nn : ∀ p ∈ primesUpTo X,
      0 ≤ idealVonMangoldt K p -
        if isSplitPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0 := by
    intro p hpP
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    split_ifs with hs
    · rw [idealVonMangoldt_prime_of_isSplit K hp hs, sub_self]
    · rw [sub_zero]; exact idealVonMangoldt_nonneg K p
  have hterm_le : ∀ p ∈ primesUpTo X,
      idealVonMangoldt K p -
        (if isSplitPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0) ≤
      if isRamifiedPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0 := by
    intro p hpP
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    by_cases hs : isSplitPrime K p
    · simp only [hs, ↓reduceIte, idealVonMangoldt_prime_of_isSplit K hp hs, sub_self]
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le))
      · exact le_rfl
    · simp only [hs, ↓reduceIte, sub_zero]
      by_cases hr : isRamifiedPrime K p
      · simp only [hr, ↓reduceIte]
        calc
          idealVonMangoldt K p ≤ (Module.finrank ℚ K : ℝ) * Λ p :=
            idealVonMangoldt_le_finrank_mul_vonMangoldt K p
          _ = (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp only [hr, ↓reduceIte, idealVonMangoldt_prime_of_unramified_not_split K hp hs hr, le_rfl]
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
  calc
    ∑ p ∈ primesUpTo X,
        (idealVonMangoldt K p -
          if isSplitPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0)
      ≤ ∑ p ∈ primesUpTo X,
          if isRamifiedPrime K p then (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ p ∈ (primesUpTo X).filter (isRamifiedPrime K),
          (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := (Finset.sum_filter _ _).symm
    _ ≤ 2 * Real.log |(NumberField.discr K : ℝ)| := sum_ramified_log_le_two_log_discr K X

/-- Over `ℚ`, `θ_ℚ(X) = ∑_{p ≤ X} log p`. -/
lemma thetaK_rat_eq (X : ℕ) :
    thetaK ℚ X = ∑ p ∈ primesUpTo X, Real.log (p : ℝ) := by
  unfold thetaK
  refine Finset.sum_congr rfl fun p hpP => ?_
  have hp : p.Prime := (Finset.mem_filter.mp hpP).2
  have hs : isSplitPrime ℚ p := by
    rw [isSplitPrime_iff_forall_e_f_one ℚ hp]
    intro v hv
    have hsum := sum_pPlaces_e_mul_f ℚ p hp
    have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    have hle : v.e * v.f ≤ 1 := by
      calc
        v.e * v.f ≤ ∑ w ∈ pPlaces ℚ p, w.e * w.f :=
          Finset.single_le_sum (f := fun w : FinPlace ℚ => w.e * w.f) (fun _ _ => Nat.zero_le _) hv
        _ = 1 := hsum.trans hrank
    have hpos : 1 ≤ v.e * v.f := Nat.mul_pos v.e_pos v.f_pos
    exact mul_eq_one.mp (le_antisymm hle hpos)
  rw [idealVonMangoldt_prime_of_isSplit ℚ hp hs, Module.finrank_self, Nat.cast_one, one_mul]

end GaloisSplitting

section AbelSummation

/-- Discrete Abel summation by parts on `[2, X]` with logarithmic weights. -/
lemma discrete_abel_summation (c : ℕ → ℝ) (X : ℕ) (hX : 2 ≤ X) :
    let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 2 m, c k * Real.log (k : ℝ)
    ∑ k ∈ Finset.Icc 2 X, c k =
      S X / Real.log (X : ℝ) +
        ∑ m ∈ Finset.Ico 2 X, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  induction X, hX using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  | succ k hk ih =>
    intro S
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 2 (k + 1) = insert k (Finset.Ico 2 k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_Icc : k + 1 ∉ Finset.Icc 2 k := by simp
    have hnot_Ico : k ∉ Finset.Ico 2 k := by simp
    have hSk1 : S (k + 1) = S k + c (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) := by
      dsimp only [S]
      rw [hIcc, Finset.sum_insert hnot_Icc, add_comm]
    have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
    rw [hIcc, Finset.sum_insert hnot_Icc, ih, hIco, Finset.sum_insert hnot_Ico, hSk1]
    field_simp [hlogk, hlogk1]
    ring

/-- Elementary step bound: `0 ≤ 1 / log m - 1 / log (m + 1) ≤ 1 / (m * (log m)^2)` for `m ≥ 2`. -/
lemma inv_log_step_bound {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) ∧
    1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) ≤
      1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
  have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogm_pos hlogm_le
  have hdiff_eq : 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) =
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) /
        (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
    field_simp [hlogm_pos.ne', hlogm1_pos.ne']
  have hlog_diff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    have halg : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      push_cast; field_simp [hm_pos.ne']; ring
    linarith
  constructor
  · rw [hdiff_eq]
    exact div_nonneg (sub_nonneg.mpr hlogm_le) (mul_nonneg hlogm_pos.le hlogm1_pos.le)
  · rw [hdiff_eq]
    calc
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
        ≤ (1 / (m : ℝ)) / (Real.log (m : ℝ) * Real.log (m : ℝ)) :=
          div_le_div₀ (by positivity) hlog_diff (mul_pos hlogm_pos hlogm_pos)
            (mul_le_mul_of_nonneg_left hlogm_le hlogm_pos.le)
      _ = 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
          rw [sq, div_div]

/-- Elementary telescoping bound: `∑_{m=1}^{X} 1 / √m ≤ 2 * √X`. -/
lemma sum_inv_sqrt_Icc_le (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
  induction X with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hsqk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        nlinarith
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      rw [div_le_iff₀ hsqk1_pos]
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
      nlinarith
    linarith

/-- Elementary telescoping bound: `∑_{m=2}^{X-1} 1 / √m ≤ 2 * √X`. -/
lemma sum_inv_sqrt_Ico_le (X : ℕ) :
    ∑ m ∈ Finset.Ico 2 X, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
  have hsub : Finset.Ico 2 X ⊆ Finset.Icc 1 X := fun m hm => by
    have hm' := Finset.mem_Ico.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hm'.2.le⟩
  calc
    ∑ m ∈ Finset.Ico 2 X, (1 : ℝ) / Real.sqrt (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / Real.sqrt (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 * Real.sqrt (X : ℝ) := sum_inv_sqrt_Icc_le X

end AbelSummation

section MainTheorem

/-- Uniform Chebyshev theta difference bound `|θ_split(K, m) - θ_ℚ(m) / n|`
for Galois number fields `K / ℚ` and all `m ≥ 2`. -/
private lemma theta_split_sub_rat_bound :
    ∃ C_theta : ℝ, 0 < C_theta ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (m : ℕ), 2 ≤ m →
        |thetaSplit K m - thetaK ℚ m / (Module.finrank ℚ K : ℝ)| ≤
          C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) *
            (Real.log (m : ℝ) + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hpsi⟩ := chebyshev_psi_estimate
  let D_Q : ℝ := Real.log |(NumberField.discr ℚ : ℝ)|
  have hD_Q_nn : 0 ≤ D_Q := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr ℚ| := Int.one_le_abs (NumberField.discr_ne_zero ℚ)
    exact_mod_cast this
  let C_theta : ℝ := 2 * C₀ + 4 + 2 * C₀ * D_Q + 8
  have hC_theta_pos : 0 < C_theta := by
    dsimp only [C_theta]; nlinarith [hC₀_pos, hD_Q_nn]
  refine ⟨C_theta, hC_theta_pos, fun K _ _ _ m hm => ?_⟩
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  let logD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hlogD_nn : 0 ≤ logD := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlogm : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < m))).mpr
      (he.trans (by exact_mod_cast hm))
  have hsqm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]
    norm_num; exact_mod_cast (by omega : 1 ≤ m)
  have hK_psi : |psiK K m - (m : ℝ)| ≤
      C₀ * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) :=
    hpsi K m hm
  have hK_hp : |psiK K m - thetaK K m| ≤ (n : ℝ) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (thetaK_le_psiK K m))]
    exact psiK_sub_thetaK_le K m hm
  have hK_ram : |thetaK K m - (n : ℝ) * thetaSplit K m| ≤ 2 * logD :=
    abs_thetaK_sub_finrank_mul_thetaSplit_le K m
  have hK_split : |(n : ℝ) * thetaSplit K m - (m : ℝ)| ≤
      (C₀ + 2 + 4) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
    have htri : |(n : ℝ) * thetaSplit K m - (m : ℝ)| ≤
        |psiK K m - (m : ℝ)| + |psiK K m - thetaK K m| + |thetaK K m - (n : ℝ) * thetaSplit K m| := by
      have heq : (n : ℝ) * thetaSplit K m - (m : ℝ) =
          (psiK K m - (m : ℝ)) - (psiK K m - thetaK K m) - (thetaK K m - (n : ℝ) * thetaSplit K m) := by ring
      rw [heq]
      calc
        |(psiK K m - (m : ℝ)) - (psiK K m - thetaK K m) - (thetaK K m - (n : ℝ) * thetaSplit K m)|
          ≤ |(psiK K m - (m : ℝ)) - (psiK K m - thetaK K m)| + |thetaK K m - (n : ℝ) * thetaSplit K m| :=
            abs_sub _ _
        _ ≤ |psiK K m - (m : ℝ)| + |psiK K m - thetaK K m| + |thetaK K m - (n : ℝ) * thetaSplit K m| := by
            linarith [abs_sub (psiK K m - (m : ℝ)) (psiK K m - thetaK K m)]
    have hhp_le : (n : ℝ) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
        2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
      have h1 : (n : ℝ) ≤ 2 * ((n : ℝ) * Real.log (m : ℝ) + logD) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (by linarith : 0 ≤ Real.log (m : ℝ)))
      linarith
    have hram_le : 2 * logD ≤
        4 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by nlinarith
      have h2 : logD ≤ (n : ℝ) * Real.log (m : ℝ) + logD := by nlinarith
      nlinarith
    linarith
  have hQ_psi : |psiK ℚ m - (m : ℝ)| ≤
      C₀ * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + D_Q) := by
    simpa [psiK, D_Q, Module.finrank_self] using hpsi ℚ m hm
  have hQ_hp : |psiK ℚ m - thetaK ℚ m| ≤ Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (thetaK_le_psiK ℚ m))]
    simpa [Module.finrank_self] using psiK_sub_thetaK_le ℚ m hm
  have hQ_theta : |thetaK ℚ m - (m : ℝ)| ≤
      (C₀ + 2 * C₀ * D_Q + 2) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) := by
    have htri : |thetaK ℚ m - (m : ℝ)| ≤ |psiK ℚ m - (m : ℝ)| + |psiK ℚ m - thetaK ℚ m| := by
      have heq : thetaK ℚ m - (m : ℝ) = (psiK ℚ m - (m : ℝ)) - (psiK ℚ m - thetaK ℚ m) := by ring
      rw [heq]; exact abs_sub _ _
    have h1 : Real.log (m : ℝ) + D_Q ≤ (1 + 2 * D_Q) * Real.log (m : ℝ) := by nlinarith
    have h2 : C₀ * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + D_Q) ≤
        (C₀ + 2 * C₀ * D_Q) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) := by
      have hfac : 0 ≤ C₀ * Real.sqrt (m : ℝ) * Real.log (m : ℝ) :=
        mul_nonneg (mul_nonneg hC₀_pos.le (Real.sqrt_nonneg _)) (by linarith)
      have := mul_le_mul_of_nonneg_left h1 hfac
      linarith
    have h3 : Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
        2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) := by
      have hfac : 0 ≤ Real.sqrt (m : ℝ) * Real.log (m : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log (m : ℝ) by linarith) hfac
      linarith
    linarith
  have hdiff_eq : thetaSplit K m - thetaK ℚ m / (n : ℝ) =
      (((n : ℝ) * thetaSplit K m - (m : ℝ)) - (thetaK ℚ m - (m : ℝ))) / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  rw [hdiff_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  have htri : |((n : ℝ) * thetaSplit K m - (m : ℝ)) - (thetaK ℚ m - (m : ℝ))| ≤
      |(n : ℝ) * thetaSplit K m - (m : ℝ)| + |thetaK ℚ m - (m : ℝ)| := abs_sub _ _
  have hQ_to_n : (C₀ + 2 * C₀ * D_Q + 2) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) ≤
      (C₀ + 2 * C₀ * D_Q + 2) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
    have hinner : Real.log (m : ℝ) ≤ (n : ℝ) * Real.log (m : ℝ) + logD := by nlinarith
    have hfac : 0 ≤ (C₀ + 2 * C₀ * D_Q + 2) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) :=
      mul_nonneg (mul_nonneg (by nlinarith [hC₀_pos, hD_Q_nn]) (Real.sqrt_nonneg _)) (by linarith)
    exact mul_le_mul_of_nonneg_left hinner hfac
  have hrhs_eq : C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + logD / (n : ℝ)) * (n : ℝ) =
      C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
    field_simp [hn_pos.ne']
  rw [hrhs_eq]
  have hC_ge : (C₀ + 2 + 4) + (C₀ + 2 * C₀ * D_Q + 2) ≤ C_theta := by
    dsimp only [C_theta]; linarith
  have hfac_nn : 0 ≤ Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by nlinarith)
  calc
    |((n : ℝ) * thetaSplit K m - (m : ℝ)) - (thetaK ℚ m - (m : ℝ))|
      ≤ (C₀ + 2 + 4) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) +
          (C₀ + 2 * C₀ * D_Q + 2) * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by
        linarith
    _ = ((C₀ + 2 + 4) + (C₀ + 2 * C₀ * D_Q + 2)) *
          (Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD)) := by ring
    _ ≤ C_theta * (Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD)) :=
        mul_le_mul_of_nonneg_right hC_ge hfac_nn
    _ = C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * ((n : ℝ) * Real.log (m : ℝ) + logD) := by ring

/-- Uniform split-prime counting estimate for Galois number fields `K / ℚ`
and all `X ≥ 100`. -/
theorem beal55_split_prime_estimate_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      let n := Module.finrank ℚ K
      ∀ X : ℕ, 100 ≤ X →
        |(((primesUpTo X).filter (isSplitPrime K)).card : ℝ) -
            ((primesUpTo X).card : ℝ) / (n : ℝ)| ≤
          C * Real.sqrt (X : ℝ) *
            (Real.log (X : ℝ) + Real.log |(NumberField.discr K : ℝ)| / (n : ℝ)) := by
  obtain ⟨C_theta, hC_theta_pos, hS_bound_all⟩ := theta_split_sub_rat_bound
  refine ⟨9 * C_theta, by linarith, fun K _ _ _ => ?_⟩
  intro n X hX100
  have hX2 : 2 ≤ X := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  let logD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hlogD_nn : 0 ≤ logD := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlog_ge_half : ∀ m : ℕ, 2 ≤ m → (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    intro m hm
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < m))).mpr
      (he.trans (by exact_mod_cast hm))
  have hS_bound : ∀ m : ℕ, 2 ≤ m →
      |thetaSplit K m - thetaK ℚ m / (n : ℝ)| ≤
        C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + logD / (n : ℝ)) :=
    fun m hm => hS_bound_all K m hm
  -- Step 2: Apply discrete Abel summation to `c k`.
  let c : ℕ → ℝ := fun k =>
    (if k.Prime ∧ isSplitPrime K k then (1 : ℝ) else 0) - (if k.Prime then (1 : ℝ) / (n : ℝ) else 0)
  let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 2 m, c k * Real.log (k : ℝ)
  have hsum_c : ∑ k ∈ Finset.Icc 2 X, c k =
      (((primesUpTo X).filter (isSplitPrime K)).card : ℝ) - ((primesUpTo X).card : ℝ) / (n : ℝ) := by
    simp only [c, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.Icc 2 X, (if k.Prime ∧ isSplitPrime K k then (1 : ℝ) else 0) =
        (((primesUpTo X).filter (isSplitPrime K)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext k
      simp only [primesUpTo, Finset.mem_filter]
      tauto
    have h2 : ∑ k ∈ Finset.Icc 2 X, (if k.Prime then (1 : ℝ) / (n : ℝ) else 0) =
        ((primesUpTo X).card : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [primesUpTo, div_eq_mul_inv]
    rw [h1, h2]
  have hS_eq : ∀ m : ℕ, S m = thetaSplit K m - thetaK ℚ m / (n : ℝ) := by
    intro m
    dsimp only [S, c]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.Icc 2 m, (if k.Prime ∧ isSplitPrime K k then (1 : ℝ) else 0) * Real.log (k : ℝ) =
        thetaSplit K m := by
      unfold thetaSplit primesUpTo
      rw [Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have h2 : ∑ k ∈ Finset.Icc 2 m, (if k.Prime then (1 : ℝ) / (n : ℝ) else 0) * Real.log (k : ℝ) =
        thetaK ℚ m / (n : ℝ) := by
      rw [thetaK_rat_eq, Finset.sum_div]
      unfold primesUpTo
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [h1, h2]
  have habel := discrete_abel_summation c X hX2
  dsimp only at habel
  rw [hsum_c] at habel
  -- Step 3: Bound the boundary term and the Abel sum term.
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_half : (1 / 2 : ℝ) ≤ Real.log (X : ℝ) := hlog_ge_half X hX2
  have hterm1 : |S X / Real.log (X : ℝ)| ≤
      C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) := by
    rw [abs_div, abs_of_pos hlogX_pos, hS_eq X, div_le_iff₀ hlogX_pos]
    calc
      |thetaSplit K X - thetaK ℚ X / (n : ℝ)|
        ≤ C_theta * Real.sqrt (X : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) :=
          hS_bound X hX2
      _ = C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) * Real.log (X : ℝ) := by ring
  have hterm2 : |∑ m ∈ Finset.Ico 2 X, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))| ≤
      8 * C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Ico 2 X,
        |S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))| ≤
          C_theta * (1 + 2 * (logD / (n : ℝ))) * (1 / Real.sqrt (m : ℝ)) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hlogm_half : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := hlog_ge_half m hm2
      have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
      obtain ⟨hstep_nn, hstep_le⟩ := inv_log_step_bound hm2
      rw [abs_mul, abs_of_nonneg hstep_nn, hS_eq m]
      have h1 : |thetaSplit K m - thetaK ℚ m / (n : ℝ)| *
          (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          (C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + logD / (n : ℝ))) *
            (1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)) :=
        mul_le_mul (hS_bound m hm2) hstep_le hstep_nn (mul_nonneg
          (mul_nonneg (mul_nonneg hC_theta_pos.le (Real.sqrt_nonneg _)) hlogm_pos.le)
          (add_nonneg hlogm_pos.le (div_nonneg hlogD_nn hn_pos.le)))
      have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have halg : (C_theta * Real.sqrt (m : ℝ) * Real.log (m : ℝ) * (Real.log (m : ℝ) + logD / (n : ℝ))) *
          (1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)) =
          C_theta * (1 + (logD / (n : ℝ)) / Real.log (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) := by
        field_simp [hm_pos.ne', hsqm_pos.ne', hlogm_pos.ne']
        nlinarith [hsq_m]
      have hlog_inv : (logD / (n : ℝ)) / Real.log (m : ℝ) ≤ 2 * (logD / (n : ℝ)) := by
        rw [div_le_iff₀ hlogm_pos]
        have : 0 ≤ logD / (n : ℝ) := div_nonneg hlogD_nn hn_pos.le
        nlinarith
      have h2 : C_theta * (1 + (logD / (n : ℝ)) / Real.log (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) ≤
          C_theta * (1 + 2 * (logD / (n : ℝ))) * (1 / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC_theta_pos.le)
          (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      linarith
    calc
      |∑ m ∈ Finset.Ico 2 X, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))|
        ≤ ∑ m ∈ Finset.Ico 2 X, |S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico 2 X, C_theta * (1 + 2 * (logD / (n : ℝ))) * (1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = C_theta * (1 + 2 * (logD / (n : ℝ))) * ∑ m ∈ Finset.Ico 2 X, (1 : ℝ) / Real.sqrt (m : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_theta * (1 + 2 * (logD / (n : ℝ))) * (2 * Real.sqrt (X : ℝ)) := by
          have hnn : 0 ≤ C_theta * (1 + 2 * (logD / (n : ℝ))) :=
            mul_nonneg hC_theta_pos.le (by linarith [div_nonneg hlogD_nn hn_pos.le])
          exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_Ico_le X) hnn
      _ ≤ 8 * C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) := by
          have h1 : 1 + 2 * (logD / (n : ℝ)) ≤ 4 * (Real.log (X : ℝ) + logD / (n : ℝ)) := by
            have : 0 ≤ logD / (n : ℝ) := div_nonneg hlogD_nn hn_pos.le
            linarith
          have hfac : 0 ≤ 2 * C_theta * Real.sqrt (X : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) hC_theta_pos.le) (Real.sqrt_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left h1 hfac
          linarith
  rw [habel]
  calc
    |S X / Real.log (X : ℝ) +
        ∑ m ∈ Finset.Ico 2 X, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))|
      ≤ |S X / Real.log (X : ℝ)| +
          |∑ m ∈ Finset.Ico 2 X, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) +
          8 * C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) := by
        exact add_le_add hterm1 hterm2
    _ = 9 * C_theta * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + logD / (n : ℝ)) := by ring

end MainTheorem

end Beal55Split
