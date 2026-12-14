import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Basic

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPrimes (Apache-2.0). -/

/-! Prime ideals over a rational prime in a cyclotomic field of prime conductor. -/

open NumberField Ideal IsCyclotomicExtension.Rat
open scoped Classical
noncomputable section
namespace CMGold

def idealOver (K : Type) [Field K] [NumberField K] (q : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)

def cycloInertia (p q : ℕ) : ℕ :=
  if q = 2 then 1 else orderOf (q : ZMod p)

section
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : Ideal (𝓞 K)}

private lemma span_prime_ne_bot (hq : Nat.Prime q) : span {(q : ℤ)} ≠ ⊥ :=
  mt span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)

lemma mem_idealOver (hq : Nat.Prime q) :
    P ∈ idealOver K q ↔ P ∈ (span {(q : ℤ)}).primesOver (𝓞 K) := by
  have : Fact q.Prime := ⟨hq⟩
  exact IsDedekindDomain.mem_primesOverFinset_iff (span_prime_ne_bot hq) (𝓞 K)

lemma idealOver_card (K : Type) [Field K] [NumberField K] (hq : Nat.Prime q) :
    (idealOver K q).card = ((span {(q : ℤ)}).primesOver (𝓞 K)).ncard := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← Set.ncard_coe_finset, idealOver, IsDedekindDomain.coe_primesOverFinset
    (span_prime_ne_bot hq)]

lemma prime_of_mem_idealOver (hq : Nat.Prime q) (hP : P ∈ idealOver K q) : Prime P :=
  Ideal.prime_of_mem_primesOver (span_prime_ne_bot hq) ((mem_idealOver hq).mp hP)

lemma mem_idealOver_of_mem (hq : Nat.Prime q) (hP : Prime P) (hm : (q : 𝓞 K) ∈ P) :
    P ∈ idealOver K q := by
  have : Fact q.Prime := ⟨hq⟩
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
  refine (mem_idealOver hq).mpr ⟨inferInstance, ⟨hmax.eq_of_le ?_ ?_⟩⟩
  · exact (inferInstance : (under ℤ P).IsPrime).ne_top
  · rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm

lemma exists_mem_idealOver (hP : Prime P) : ∃ q : ℕ, q.Prime ∧ P ∈ idealOver K q := by
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨q, _, _, hm, hq, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact ⟨q, hq, mem_idealOver_of_mem hq hP hm⟩

lemma mem_idealOver_of_prime_pow (hq : Nat.Prime q) (hP : Prime P) {k : ℕ}
    (hk : 0 < k) {I : Ideal (𝓞 K)} (hd : P ∣ I) (hn : absNorm I = q ^ k) :
    P ∈ idealOver K q := by
  refine mem_idealOver_of_mem hq hP (((Ideal.isPrime_of_prime hP).pow_mem_iff_mem k hk).mp ?_)
  rw [← Nat.cast_pow, ← hn]
  exact (Ideal.dvd_iff_le.mp hd) (absNorm_mem I)

end

section
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact (p = 8)] [NeZero p]
  [hK : IsCyclotomicExtension {p} ℚ K] {q : ℕ} {P : Ideal (𝓞 K)}
include hp hK

lemma cycloInertia_eq (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    cycloInertia p q = P.inertiaDeg ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  have hx := hp.out
  subst p
  by_cases hqp : q = 2
  · subst q
    rw [cycloInertia, ite_eq_left rfl, inertiaDeg_eq_of_prime_pow 2 2 K P]
  · have hd := show ¬ q ∣ 8 from fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (show q ∣ 2^3 from h)))
    rw [cycloInertia, ite_eq_right hqp, inertiaDeg_eq_of_not_dvd q K P hd]

lemma cycloInertia_pos_of_mem (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    0 < cycloInertia p q := by
  have := ((mem_idealOver hq).mp hP).1
  rw [cycloInertia_eq p hq hP]
  exact Ideal.inertiaDeg_pos P ℤ

lemma absNorm_of_mem_idealOver (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    absNorm P = q ^ cycloInertia p q := by
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  rw [cycloInertia_eq p hq hP]
  exact (Ideal.pow_inertiaDeg q P).symm

lemma cyclo_absNorm_prime (hP : Prime P) :
    absNorm P = 2 ∨ ∃ k : ℕ, 0 < k ∧ absNorm P = p * k + 1 := by
  obtain ⟨q, hq, hm⟩ := exists_mem_idealOver hP
  have hpos : 1 < absNorm P := by
    rw [absNorm_of_mem_idealOver p hq hm]
    exact one_lt_pow₀ hq.one_lt (cycloInertia_pos_of_mem p hq hm).ne'
  by_cases he : q = 2
  · subst q
    left
    rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_left rfl, pow_one]
  · have hcast : (absNorm P : ZMod p) = 1 := by
      rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_right he, Nat.cast_pow,
        pow_orderOf_eq_one]
    have : Fact (1 < p) := ⟨by rw [hp.out]; decide⟩
    have hmod : absNorm P % p = 1 := by
      rw [← ZMod.val_natCast, hcast, ZMod.val_one]
    have hd := Nat.div_add_mod (absNorm P) p
    rw [hmod] at hd
    right
    refine ⟨absNorm P / p, ?_, hd.symm⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
    omega

lemma cyclo_prime_eq_of_absNorm {Q : Ideal (𝓞 K)} (hP : Prime P) (hQ : Prime Q)
    (h1 : absNorm P = 2) (h2 : absNorm Q = 2) : P = Q := by
  have hx := hp.out
  subst p
  have hcard : (idealOver K 2).card ≤ 1 := by
    rw [idealOver_card K Nat.prime_two, ncard_primesOver_of_prime_pow 2 2 K]
  exact Finset.card_le_one.mp hcard P (mem_idealOver_of_mem Nat.prime_two hP (h1 ▸ absNorm_mem P))
    Q (mem_idealOver_of_mem Nat.prime_two hQ (h2 ▸ absNorm_mem Q))

end

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact (p = 8)] [NeZero p]
  [hK : IsCyclotomicExtension {p} ℚ K]

include hp hK
lemma card_idealOver_mul_inertia {q : ℕ} (hq : Nat.Prime q) :
    (idealOver K q).card * cycloInertia p q = if q = 2 then 1 else p.totient := by
  have : Fact q.Prime := ⟨hq⟩
  have hx := hp.out
  subst p
  rw [idealOver_card K hq, cycloInertia]
  by_cases he : q = 2
  · subst q
    rw [ncard_primesOver_of_prime_pow 2 2 K, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · have hd := show ¬ q ∣ 8 from fun h => he ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (show q ∣ 2^3 from h)))
    have := IsCyclotomicExtension.isGalois {8} ℚ K
    have hm := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (span {(q : ℤ)}) (𝓞 K) Gal(K/ℚ)
    rw [ramificationIdxIn_eq_of_not_dvd q K hd, inertiaDegIn_eq_of_not_dvd q K hd, one_mul,
      IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank 8 K] at hm
    rw [ite_eq_right he, ite_eq_right he]
    exact hm

lemma cyclo_card_prime_le (n : ℕ) :
    ((idealLayer K n).filter Prime).card ≤ p.totient := by
  by_cases hn : ((idealLayer K n).filter Prime).Nonempty
  · obtain ⟨P, hP⟩ := hn
    obtain ⟨hm, hpP⟩ := Finset.mem_filter.mp hP
    obtain ⟨q, hq, hPq⟩ := exists_mem_idealOver hpP
    have he := (mem_idealLayer.mp hm).2.symm.trans (absNorm_of_mem_idealOver p hq hPq)
    have hpos := cycloInertia_pos_of_mem p hq hPq
    refine le_trans (Finset.card_le_card (t := idealOver K q) ?_) ?_
    · intro Q hQ
      obtain ⟨hmQ, hpQ⟩ := Finset.mem_filter.mp hQ
      exact mem_idealOver_of_prime_pow hq hpQ hpos (dvd_refl Q)
        ((mem_idealLayer.mp hmQ).2.trans he)
    · refine (Nat.le_mul_of_pos_right _ hpos).trans ?_
      rw [card_idealOver_mul_inertia K p hq]
      have := Nat.totient_pos.mpr (NeZero.pos p)
      split <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

end CMGold
end
