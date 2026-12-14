import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman

open Finset BigOperators

namespace FouvryRadziwill

def nGcd (n₁ n₂ : ℕ) : ℕ := Nat.gcd n₁ n₂

def nSmooth (n₁ n₂ : ℕ) : ℕ :=
  BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂)

def nPrime1 (n₁ n₂ : ℕ) : ℕ :=
  (n₁ / Nat.gcd n₁ n₂) / nSmooth n₁ n₂

def nRed2 (n₁ n₂ : ℕ) : ℕ := n₂ / Nat.gcd n₁ n₂

lemma nGcd_pos {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) : 1 ≤ nGcd n₁ n₂ :=
  Nat.gcd_pos_of_pos_left n₂ (by omega)

private lemma div_nGcd_pos {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) : 1 ≤ n₁ / Nat.gcd n₁ n₂ :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n₁ n₂)) (nGcd_pos h1)

lemma nSmooth_pos {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) : 1 ≤ nSmooth n₁ n₂ :=
  BettinChandee.gcdInfty_pos (div_nGcd_pos h1)

lemma nPrime1_pos {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) : 1 ≤ nPrime1 n₁ n₂ :=
  Nat.div_pos
    (Nat.le_of_dvd (div_nGcd_pos h1) (BettinChandee.gcdInfty_dvd _ _))
    (nSmooth_pos h1)

lemma nRed2_pos {n₁ n₂ : ℕ} (h2 : 1 ≤ n₂) : 1 ≤ nRed2 n₁ n₂ :=
  Nat.div_pos
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n₁ n₂))
    (Nat.gcd_pos_of_pos_right n₁ (by omega))

lemma n1_eq_decomp {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) :
    n₁ = nGcd n₁ n₂ * nSmooth n₁ n₂ * nPrime1 n₁ n₂ := by
  have _ := h1
  unfold nGcd nPrime1 nSmooth
  rw [mul_assoc, BettinChandee.gcdInfty_mul_div, Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)]

lemma n2_eq_decomp {n₁ n₂ : ℕ} : n₂ = nGcd n₁ n₂ * nRed2 n₁ n₂ :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)).symm

lemma nSmooth_prime_dvd {n₁ n₂ p : ℕ} (h1 : 1 ≤ n₁) (hp : p.Prime)
    (hpd : p ∣ nSmooth n₁ n₂) : p ∣ nGcd n₁ n₂ := by
  have hdiv0 : n₁ / Nat.gcd n₁ n₂ ≠ 0 := by
    have := div_nGcd_pos (n₂ := n₂) h1
    omega
  unfold nSmooth BettinChandee.gcdInfty at hpd
  rw [ite_eq_right_iff.mpr (fun h => absurd h hdiv0)] at hpd
  obtain ⟨q, hqmem, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
  have hqf := Finset.mem_filter.mp hqmem
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  rw [hpeq]
  exact hqf.2

lemma nPrime1_coprime_nGcd {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) :
    Nat.Coprime (nPrime1 n₁ n₂) (nGcd n₁ n₂) :=
  (BettinChandee.coprime_div_gcdInfty (nGcd_pos h1) (div_nGcd_pos h1)).symm

lemma nPrime1_coprime_nSmooth {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) :
    Nat.Coprime (nPrime1 n₁ n₂) (nSmooth n₁ n₂) :=
  (BettinChandee.gcdInfty_coprime_div (div_nGcd_pos h1)).symm

lemma nSmooth_mul_nPrime1_coprime_nRed2 {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) :
    Nat.Coprime (nSmooth n₁ n₂ * nPrime1 n₁ n₂) (nRed2 n₁ n₂) := by
  have hmul : nSmooth n₁ n₂ * nPrime1 n₁ n₂ = n₁ / Nat.gcd n₁ n₂ :=
    BettinChandee.gcdInfty_mul_div _ _
  rw [hmul]
  exact Nat.coprime_div_gcd_div_gcd (nGcd_pos h1)

lemma nPrime1_coprime_nRed2 {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) :
    Nat.Coprime (nPrime1 n₁ n₂) (nRed2 n₁ n₂) :=
  (nSmooth_mul_nPrime1_coprime_nRed2 h1).symm.coprime_mul_left_right.symm

lemma decomp_diff_ne_zero {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (hd_lt : nGcd n₁ n₂ < n₁) :
    ((nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℤ) - (nRed2 n₁ n₂ : ℤ) ≠ 0 := by
  have _ := h2
  intro hzero
  have heqZ : ((nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℤ) = (nRed2 n₁ n₂ : ℤ) :=
    sub_eq_zero.mp hzero
  have heq : nSmooth n₁ n₂ * nPrime1 n₁ n₂ = nRed2 n₁ n₂ := by exact_mod_cast heqZ
  have hcop : Nat.Coprime (nSmooth n₁ n₂ * nPrime1 n₁ n₂) (nSmooth n₁ n₂ * nPrime1 n₁ n₂) := by
    have h := nSmooth_mul_nPrime1_coprime_nRed2 (n₂ := n₂) h1
    rwa [← heq] at h
  have hone : nSmooth n₁ n₂ * nPrime1 n₁ n₂ = 1 := by
    simpa [Nat.Coprime, Nat.gcd_self] using hcop
  have hn1 := n1_eq_decomp (n₂ := n₂) h1
  rw [mul_assoc, hone, mul_one] at hn1
  omega

lemma decomp_unique {n₁ n₂ d d₁ ν₁' ν₂ : ℕ}
    (hn1 : n₁ = d * d₁ * ν₁') (hn2 : n₂ = d * ν₂)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hν₁' : 1 ≤ ν₁') (hν₂ : 1 ≤ ν₂)
    (hsm : ∀ p, p.Prime → p ∣ d₁ → p ∣ d)
    (hcop1 : Nat.Coprime ν₁' d) (hcop2 : Nat.Coprime (d₁ * ν₁') ν₂) :
    nGcd n₁ n₂ = d ∧ nSmooth n₁ n₂ = d₁ ∧ nPrime1 n₁ n₂ = ν₁' ∧ nRed2 n₁ n₂ = ν₂ := by
  have _ := hν₂
  have hgcd : nGcd n₁ n₂ = d := by
    unfold nGcd
    rw [hn1, hn2, mul_assoc, Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]
  have hdiv1 : n₁ / Nat.gcd n₁ n₂ = d₁ * ν₁' := by
    have : Nat.gcd n₁ n₂ = d := hgcd
    rw [this, hn1, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  have hred2 : nRed2 n₁ n₂ = ν₂ := by
    unfold nRed2
    have : Nat.gcd n₁ n₂ = d := hgcd
    rw [this, hn2, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  have hgi_d1 : BettinChandee.gcdInfty d d₁ = d₁ := by
    have hd10 : d₁ ≠ 0 := by omega
    unfold BettinChandee.gcdInfty
    rw [ite_eq_right_iff.mpr (fun h => absurd h hd10)]
    have hfilt : d₁.primeFactors.filter (fun p => p ∣ d) = d₁.primeFactors := by
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp
      exact hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [hfilt]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hd10
  have hsm_eq : nSmooth n₁ n₂ = d₁ := by
    unfold nSmooth
    have : Nat.gcd n₁ n₂ = d := hgcd
    rw [hdiv1, this, BettinChandee.gcdInfty_mul hd₁ hν₁', hgi_d1,
      BettinChandee.gcdInfty_eq_one_of_coprime hν₁' hcop1.symm, mul_one]
  have hpr_eq : nPrime1 n₁ n₂ = ν₁' := by
    unfold nPrime1
    rw [hdiv1, hsm_eq, Nat.mul_div_cancel_left _ (by omega : 0 < d₁)]
  exact ⟨hgcd, hsm_eq, hpr_eq, hred2⟩

private lemma int_modEq_invVal_mul {m n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ((m : ℤ) * (BettinChandee.invVal m n : ℤ)) ≡ 1 [ZMOD (n : ℤ)] := by
  have h := BettinChandee.invVal_mul_modEq hn hcop
  exact_mod_cast h

private lemma int_modEq_mul_iff_and {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (x y : ℤ) :
    (x ≡ y [ZMOD (q₁ : ℤ)] ∧ x ≡ y [ZMOD (q₂ : ℤ)]) ↔
      x ≡ y [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Nat.cast_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact hcop.isCoprime.mul_dvd h1 h2
  · intro h
    exact ⟨(dvd_mul_right (q₁ : ℤ) (q₂ : ℤ)).trans h, (dvd_mul_left (q₂ : ℤ) (q₁ : ℤ)).trans h⟩

lemma exists_crt_sol {q₁ q₂ n₁ n₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq12 : q₁ ≠ q₂)
    (hn1 : Nat.Coprime n₁ q₁) (hn2 : Nat.Coprime n₂ q₂) (a : ℤ) :
    ∃ m0 : ℤ, ∀ m : ℤ,
      (m * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)] ∧ m * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)]) ↔
        m ≡ m0 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr hq12
  let r₁ : ℤ := a * (BettinChandee.invVal n₁ q₁ : ℤ)
  let r₂ : ℤ := a * (BettinChandee.invVal n₂ q₂ : ℤ)
  let m0 : ℤ :=
    r₁ * ((q₂ : ℤ) * (BettinChandee.invVal q₂ q₁ : ℤ)) +
    r₂ * ((q₁ : ℤ) * (BettinChandee.invVal q₁ q₂ : ℤ))
  have hm0_1 : m0 ≡ r₁ [ZMOD (q₁ : ℤ)] := by
    have h1 : r₁ * ((q₂ : ℤ) * (BettinChandee.invVal q₂ q₁ : ℤ)) ≡ r₁ * 1 [ZMOD (q₁ : ℤ)] :=
      Int.ModEq.mul_left r₁ (int_modEq_invVal_mul hq1.one_le hcop12.symm)
    have h2 : r₂ * ((q₁ : ℤ) * (BettinChandee.invVal q₁ q₂ : ℤ)) ≡ 0 [ZMOD (q₁ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hsum := h1.add h2
    simpa [m0] using hsum
  have hm0_2 : m0 ≡ r₂ [ZMOD (q₂ : ℤ)] := by
    have h1 : r₁ * ((q₂ : ℤ) * (BettinChandee.invVal q₂ q₁ : ℤ)) ≡ 0 [ZMOD (q₂ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have h2 : r₂ * ((q₁ : ℤ) * (BettinChandee.invVal q₁ q₂ : ℤ)) ≡ r₂ * 1 [ZMOD (q₂ : ℤ)] :=
      Int.ModEq.mul_left r₂ (int_modEq_invVal_mul hq2.one_le hcop12)
    have hsum := h1.add h2
    simpa [m0] using hsum
  have hiff1 : ∀ m : ℤ, m * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)] ↔ m ≡ r₁ [ZMOD (q₁ : ℤ)] := by
    intro m
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right (BettinChandee.invVal n₁ q₁ : ℤ) h
      have hinv := Int.ModEq.mul_left m (int_modEq_invVal_mul hq1.one_le hn1)
      rw [mul_one] at hinv
      rw [mul_assoc] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₁ : ℤ) h
      have hinv := Int.ModEq.mul_left a (int_modEq_invVal_mul hq1.one_le hn1)
      rw [mul_one] at hinv
      have hcomm : r₁ * (n₁ : ℤ) = a * ((n₁ : ℤ) * (BettinChandee.invVal n₁ q₁ : ℤ)) := by
        dsimp [r₁]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  have hiff2 : ∀ m : ℤ, m * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)] ↔ m ≡ r₂ [ZMOD (q₂ : ℤ)] := by
    intro m
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right (BettinChandee.invVal n₂ q₂ : ℤ) h
      have hinv := Int.ModEq.mul_left m (int_modEq_invVal_mul hq2.one_le hn2)
      rw [mul_one] at hinv
      rw [mul_assoc] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₂ : ℤ) h
      have hinv := Int.ModEq.mul_left a (int_modEq_invVal_mul hq2.one_le hn2)
      rw [mul_one] at hinv
      have hcomm : r₂ * (n₂ : ℤ) = a * ((n₂ : ℤ) * (BettinChandee.invVal n₂ q₂ : ℤ)) := by
        dsimp [r₂]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  refine ⟨m0, fun m => ?_⟩
  rw [hiff1, hiff2, ← int_modEq_mul_iff_and hcop12]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hm0_1.symm, h2.trans hm0_2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hm0_1, h2.trans hm0_2⟩

theorem eC_crt_reciprocity
    {q₁ q₂ d d₁ ν₁' ν₂ : ℕ} {a m0 : ℤ} (h : ℤ)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq12 : q₁ ≠ q₂)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hν₁' : 1 ≤ ν₁') (hν₂ : 1 ≤ ν₂)
    (hcop_nu1_dd1 : Nat.Coprime ν₁' (d * d₁))
    (hcop_nu1_nu2 : Nat.Coprime ν₁' ν₂)
    (hcop_q1 : Nat.Coprime q₁ (d * d₁ * ν₁' * ν₂))
    (hcop_q2 : Nat.Coprime q₂ (d * d₁ * ν₁' * ν₂))
    (hm1 : m0 * ((d * d₁ * ν₁' : ℕ) : ℤ) ≡ a [ZMOD (q₁ : ℤ)])
    (hm2 : m0 * ((d * ν₂ : ℕ) : ℤ) ≡ a [ZMOD (q₂ : ℤ)]) :
    BettinChandee.eC (((h : ℤ) * m0 : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
      BettinChandee.eC (((a * h : ℤ) : ℝ) / ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(((a * h : ℤ) * (BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) / ((d * d₁ : ℕ) : ℝ)) *
      BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h * (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) / ((ν₁' * q₂ : ℕ) : ℝ)) := by
  have _ := hν₂
  have hq1_pos : 1 ≤ q₁ := hq1.one_le
  have hq2_pos : 1 ≤ q₂ := hq2.one_le
  have hcop_q1_q2 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr hq12
  have hcop_q1_dd1nu1 : Nat.Coprime q₁ (d * d₁ * ν₁') := hcop_q1.coprime_mul_right_right
  have hcop_q1_dd1 : Nat.Coprime q₁ (d * d₁) := hcop_q1_dd1nu1.coprime_mul_right_right
  have hcop_q1_nu1 : Nat.Coprime q₁ ν₁' := hcop_q1_dd1nu1.coprime_mul_left_right
  have hcop_q2_dd1nu1 : Nat.Coprime q₂ (d * d₁ * ν₁') := hcop_q2.coprime_mul_right_right
  have hcop_q2_dd1 : Nat.Coprime q₂ (d * d₁) := hcop_q2_dd1nu1.coprime_mul_right_right
  have hcop_q2_nu1 : Nat.Coprime q₂ ν₁' := hcop_q2_dd1nu1.coprime_mul_left_right
  have hcop_q2_nu2 : Nat.Coprime q₂ ν₂ := hcop_q2.coprime_mul_left_right
  have hcop_A : Nat.Coprime (ν₁' * q₁ * q₂) (d * d₁) :=
    (hcop_nu1_dd1.mul_left hcop_q1_dd1).mul_left hcop_q2_dd1
  have hcop_B_nu1 : Nat.Coprime (d * d₁ * ν₂ * q₁) ν₁' :=
    ((hcop_nu1_dd1.symm.mul_left hcop_nu1_nu2.symm).mul_left hcop_q1_nu1)
  have hcop_B_q2 : Nat.Coprime (d * d₁ * ν₂ * q₁) q₂ :=
    ((hcop_q2_dd1.symm.mul_left hcop_q2_nu2.symm).mul_left hcop_q1_q2)
  have hcop_B : Nat.Coprime (d * d₁ * ν₂ * q₁) (ν₁' * q₂) :=
    hcop_B_nu1.mul_right hcop_B_q2
  let I₁ : ℤ := (BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) : ℤ)
  let I₂ : ℤ := (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ)
  have hI1 : ((ν₁' * q₁ * q₂ : ℕ) : ℤ) * I₁ ≡ 1 [ZMOD ((d * d₁ : ℕ) : ℤ)] :=
    int_modEq_invVal_mul (Nat.mul_pos hd hd₁) hcop_A
  have hI2 : ((d * d₁ * ν₂ * q₁ : ℕ) : ℤ) * I₂ ≡ 1 [ZMOD ((ν₁' * q₂ : ℕ) : ℤ)] :=
    int_modEq_invVal_mul (Nat.mul_pos hν₁' hq2_pos) hcop_B
  have hI2_nu1 : ((d * d₁ * ν₂ * q₁ : ℕ) : ℤ) * I₂ ≡ 1 [ZMOD (ν₁' : ℤ)] :=
    hI2.of_dvd (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)
  have hI2_q2 : ((d * d₁ * ν₂ * q₁ : ℕ) : ℤ) * I₂ ≡ 1 [ZMOD (q₂ : ℤ)] :=
    hI2.of_dvd (by rw [Nat.cast_mul]; exact dvd_mul_left _ _)
  let T0 : ℤ := ((d * d₁ * ν₁' : ℕ) : ℤ) * h * m0
  let T1 : ℤ := a * h
  let T2 : ℤ := -(((ν₁' * q₁ * q₂ : ℕ) : ℤ) * (a * h * I₁))
  let T3 : ℤ := ((d * d₁ * q₁ : ℕ) : ℤ) * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h * I₂)
  have hmod_dd1 : T0 ≡ T1 + T2 + T3 [ZMOD ((d * d₁ : ℕ) : ℤ)] := by
    have h0 : T0 ≡ 0 [ZMOD ((d * d₁ : ℕ) : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T0]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have h3 : T3 ≡ 0 [ZMOD ((d * d₁ : ℕ) : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T3]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h2 : T2 ≡ -(a * h) [ZMOD ((d * d₁ : ℕ) : ℤ)] := by
      have hmul := (Int.ModEq.mul_left (-(a * h)) hI1)
      have heq : -(a * h) * (((ν₁' * q₁ * q₂ : ℕ) : ℤ) * I₁) = T2 := by dsimp [T2]; ring
      rw [heq, mul_one] at hmul
      exact hmul
    have hsum : T1 + T2 + T3 ≡ a * h + -(a * h) + 0 [ZMOD ((d * d₁ : ℕ) : ℤ)] :=
      (Int.ModEq.rfl.add h2).add h3
    have hzero : a * h + -(a * h) + 0 = 0 := by ring
    rw [hzero] at hsum
    exact h0.trans hsum.symm
  have hmod_q1 : T0 ≡ T1 + T2 + T3 [ZMOD (q₁ : ℤ)] := by
    have h0 : T0 ≡ a * h [ZMOD (q₁ : ℤ)] := by
      have hmul := Int.ModEq.mul_right h hm1
      have heq : m0 * ((d * d₁ * ν₁' : ℕ) : ℤ) * h = T0 := by dsimp [T0]; ring
      rw [heq] at hmul
      exact hmul
    have h2 : T2 ≡ 0 [ZMOD (q₁ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T2]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have h3 : T3 ≡ 0 [ZMOD (q₁ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T3]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsum : T1 + T2 + T3 ≡ a * h + 0 + 0 [ZMOD (q₁ : ℤ)] :=
      (Int.ModEq.rfl.add h2).add h3
    have hsimp : a * h + 0 + 0 = a * h := by ring
    rw [hsimp] at hsum
    exact h0.trans hsum.symm
  have hmod_nu1 : T0 ≡ T1 + T2 + T3 [ZMOD (ν₁' : ℤ)] := by
    have h0 : T0 ≡ 0 [ZMOD (ν₁' : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T0]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have h2 : T2 ≡ 0 [ZMOD (ν₁' : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      dsimp [T2]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have h3 : T3 ≡ -(a * h) [ZMOD (ν₁' : ℤ)] := by
      have hsub : ((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ) ≡ -(ν₂ : ℤ) [ZMOD (ν₁' : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        push_cast
        have : -((ν₂ : ℤ)) - ((d₁ : ℤ) * (ν₁' : ℤ) - (ν₂ : ℤ)) = (ν₁' : ℤ) * (-(d₁ : ℤ)) := by ring
        rw [this]
        exact dvd_mul_right _ _
      have h3a : T3 ≡ ((d * d₁ * q₁ : ℕ) : ℤ) * (a * (-(ν₂ : ℤ)) * h * I₂) [ZMOD (ν₁' : ℤ)] := by
        dsimp [T3]
        exact Int.ModEq.mul_left _ (Int.ModEq.mul_right I₂ (Int.ModEq.mul_right h (Int.ModEq.mul_left a hsub)))
      have h3b : ((d * d₁ * q₁ : ℕ) : ℤ) * (a * (-(ν₂ : ℤ)) * h * I₂) =
          -(a * h) * (((d * d₁ * ν₂ * q₁ : ℕ) : ℤ) * I₂) := by
        push_cast; ring
      rw [h3b] at h3a
      have h3c := Int.ModEq.mul_left (-(a * h)) hI2_nu1
      rw [mul_one] at h3c
      exact h3a.trans h3c
    have hsum : T1 + T2 + T3 ≡ a * h + 0 + -(a * h) [ZMOD (ν₁' : ℤ)] :=
      (Int.ModEq.rfl.add h2).add h3
    have hzero : a * h + 0 + -(a * h) = 0 := by ring
    rw [hzero] at hsum
    exact h0.trans hsum.symm
  have hmod_q2 : T0 ≡ T1 + T2 + T3 [ZMOD (q₂ : ℤ)] := by
    have hmul_nu2 : (ν₂ : ℤ) * T0 ≡ (ν₂ : ℤ) * (T1 + T2 + T3) [ZMOD (q₂ : ℤ)] := by
      have h0 : (ν₂ : ℤ) * T0 ≡ a * h * ((d₁ * ν₁' : ℕ) : ℤ) [ZMOD (q₂ : ℤ)] := by
        have hm := Int.ModEq.mul_right (h * ((d₁ * ν₁' : ℕ) : ℤ)) hm2
        have heq : m0 * ((d * ν₂ : ℕ) : ℤ) * (h * ((d₁ * ν₁' : ℕ) : ℤ)) = (ν₂ : ℤ) * T0 := by
          dsimp [T0]; ring
        have heq2 : a * (h * ((d₁ * ν₁' : ℕ) : ℤ)) = a * h * ((d₁ * ν₁' : ℕ) : ℤ) := by ring
        rw [heq, heq2] at hm
        exact hm
      have h2 : (ν₂ : ℤ) * T2 ≡ 0 [ZMOD (q₂ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        dsimp [T2]
        exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) _
      have h3 : (ν₂ : ℤ) * T3 ≡ a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h [ZMOD (q₂ : ℤ)] := by
        have heq : (ν₂ : ℤ) * T3 =
            (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h) * (((d * d₁ * ν₂ * q₁ : ℕ) : ℤ) * I₂) := by
          dsimp [T3]; ring
        rw [heq]
        have hm := Int.ModEq.mul_left (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h) hI2_q2
        rwa [mul_one] at hm
      have hsum : (ν₂ : ℤ) * T1 + (ν₂ : ℤ) * T2 + (ν₂ : ℤ) * T3 ≡
          (ν₂ : ℤ) * (a * h) + 0 + a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h [ZMOD (q₂ : ℤ)] :=
        (Int.ModEq.rfl.add h2).add h3
      have hleft : (ν₂ : ℤ) * (T1 + T2 + T3) = (ν₂ : ℤ) * T1 + (ν₂ : ℤ) * T2 + (ν₂ : ℤ) * T3 := by
        ring
      have hright : (ν₂ : ℤ) * (a * h) + 0 + a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h =
          a * h * ((d₁ * ν₁' : ℕ) : ℤ) := by ring
      rw [← hleft, hright] at hsum
      exact h0.trans hsum.symm
    have hdvd : (q₂ : ℤ) ∣ (ν₂ : ℤ) * ((T1 + T2 + T3) - T0) := by
      have h := Int.modEq_iff_dvd.mp hmul_nu2
      have : (ν₂ : ℤ) * (T1 + T2 + T3) - (ν₂ : ℤ) * T0 = (ν₂ : ℤ) * ((T1 + T2 + T3) - T0) := by ring
      rwa [this] at h
    exact Int.modEq_iff_dvd.mpr (hcop_q2_nu2.isCoprime.dvd_of_dvd_mul_left hdvd)
  have hmod_dd1_nu1 : T0 ≡ T1 + T2 + T3 [ZMOD ((d * d₁ * ν₁' : ℕ) : ℤ)] :=
    (int_modEq_mul_iff_and hcop_nu1_dd1.symm T0 (T1 + T2 + T3)).mp ⟨hmod_dd1, hmod_nu1⟩
  have hmod_dd1_nu1_q1 : T0 ≡ T1 + T2 + T3 [ZMOD ((d * d₁ * ν₁' * q₁ : ℕ) : ℤ)] :=
    (int_modEq_mul_iff_and hcop_q1_dd1nu1.symm T0 (T1 + T2 + T3)).mp ⟨hmod_dd1_nu1, hmod_q1⟩
  have hcop_q2_all : Nat.Coprime (d * d₁ * ν₁' * q₁) q₂ :=
    hcop_q2_dd1nu1.symm.mul_left hcop_q1_q2
  have hmod_all : T0 ≡ T1 + T2 + T3 [ZMOD ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℤ)] :=
    (int_modEq_mul_iff_and hcop_q2_all T0 (T1 + T2 + T3)).mp ⟨hmod_dd1_nu1_q1, hmod_q2⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod_all.symm
  rw [← BettinChandee.eC_add, ← BettinChandee.eC_add]
  apply BettinChandee.eC_eq_of_int_sub (k := k)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd10 : (d₁ : ℝ) ≠ 0 := by positivity
  have hnu10 : (ν₁' : ℝ) ≠ 0 := by positivity
  have hq10 : (q₁ : ℝ) ≠ 0 := by positivity
  have hq20 : (q₂ : ℝ) ≠ 0 := by positivity
  have hkR : (T0 : ℝ) - ((T1 : ℝ) + (T2 : ℝ) + (T3 : ℝ)) =
      ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  dsimp [T0, T1, T2, T3, I₁, I₂] at hkR
  push_cast at hkR ⊢
  field_simp [hd0, hd10, hnu10, hq10, hq20]
  linarith only [hkR]

def fwdDiff1 (g : ℕ → ℕ → ℕ → ℂ) (h k l : ℕ) : ℂ :=
  g h k l - g (h + 1) k l

def fwdDiff2 (g : ℕ → ℕ → ℕ → ℂ) (h k l : ℕ) : ℂ :=
  g h k l - g h (k + 1) l

def fwdDiff3 (g : ℕ → ℕ → ℕ → ℂ) (h k l : ℕ) : ℂ :=
  g h k l - g h k (l + 1)

private lemma sum_Icc_1d_mul_eq {A B : ℕ} (hAB : A ≤ B) (f g : ℕ → ℂ) :
    ∑ i ∈ Finset.Icc A B, f i * g i =
      (∑ i ∈ Finset.Icc A B, f i) * g B +
      ∑ i ∈ Finset.Ico A B, (∑ j ∈ Finset.Icc A i, f j) * (g i - g (i + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hm1_not : m + 1 ∉ Finset.Icc A m := by simp
    have hm_not : m ∉ Finset.Ico A m := by simp
    rw [hIcc, Finset.sum_insert hm1_not, ih, hIco, Finset.sum_insert hm_not,
      Finset.sum_insert hm1_not]
    ring

private lemma sum_Icc_2d_mul_eq {K₁ K₂ L₁ L₂ : ℕ} (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂)
    (U ψ : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, U k l * ψ k l =
      (∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, U k l) * ψ K₂ L₂ +
      ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, U k l') *
          (ψ K₂ l - ψ K₂ (l + 1)) +
      ∑ k ∈ Finset.Ico K₁ K₂,
        (∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, U k' l) *
          (ψ k L₂ - ψ (k + 1) L₂) +
      ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, U k' l') *
          ((ψ k l - ψ k (l + 1)) - (ψ (k + 1) l - ψ (k + 1) (l + 1))) := by
  have h1 :
      ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, U k l * ψ k l =
        ∑ l ∈ Finset.Icc L₁ L₂, (∑ k ∈ Finset.Icc K₁ K₂, U k l) * ψ K₂ l +
        ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          (∑ k' ∈ Finset.Icc K₁ k, U k' l) * (ψ k l - ψ (k + 1) l) := by
    rw [Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.Icc L₁ L₂,
        ∑ k ∈ Finset.Icc K₁ K₂, U k l * ψ k l =
          (∑ k ∈ Finset.Icc K₁ K₂, U k l) * ψ K₂ l +
          ∑ k ∈ Finset.Ico K₁ K₂,
            (∑ k' ∈ Finset.Icc K₁ k, U k' l) * (ψ k l - ψ (k + 1) l) :=
      fun l _ => sum_Icc_1d_mul_eq hK (fun k => U k l) (fun k => ψ k l)
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [h1]
  have hA := sum_Icc_1d_mul_eq hL (fun l => ∑ k ∈ Finset.Icc K₁ K₂, U k l) (fun l => ψ K₂ l)
  have hA1 : ∑ l ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, U k l =
      ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, U k l := Finset.sum_comm
  have hA2 : ∀ l ∈ Finset.Ico L₁ L₂,
      ∑ l' ∈ Finset.Icc L₁ l, ∑ k ∈ Finset.Icc K₁ K₂, U k l' =
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, U k l' :=
    fun _ _ => Finset.sum_comm
  rw [hA, hA1]
  have hA_sum :
      ∑ l ∈ Finset.Ico L₁ L₂,
          (∑ l' ∈ Finset.Icc L₁ l, ∑ k ∈ Finset.Icc K₁ K₂, U k l') *
            (ψ K₂ l - ψ K₂ (l + 1)) =
        ∑ l ∈ Finset.Ico L₁ L₂,
          (∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, U k l') *
            (ψ K₂ l - ψ K₂ (l + 1)) :=
    Finset.sum_congr rfl fun l hl => by rw [hA2 l hl]
  rw [hA_sum]
  have hB :
      ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          (∑ k' ∈ Finset.Icc K₁ k, U k' l) * (ψ k l - ψ (k + 1) l) =
        ∑ k ∈ Finset.Ico K₁ K₂,
          ((∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, U k' l) *
            (ψ k L₂ - ψ (k + 1) L₂) +
          ∑ l ∈ Finset.Ico L₁ L₂,
            (∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, U k' l') *
              ((ψ k l - ψ k (l + 1)) - (ψ (k + 1) l - ψ (k + 1) (l + 1)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hstep := sum_Icc_1d_mul_eq hL
      (fun l => ∑ k' ∈ Finset.Icc K₁ k, U k' l)
      (fun l => ψ k l - ψ (k + 1) l)
    rw [hstep]
    congr 1
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      ring
  rw [hB, Finset.sum_add_distrib]
  ring

lemma sum_Icc_3d_mul_eq {H₁ H₂ K₁ K₂ L₁ L₂ : ℕ}
    (hH : H₁ ≤ H₂) (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂)
    (F g : ℕ → ℕ → ℕ → ℂ) :
    ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
        F h k l * g h k l =
      (∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, F h k l) *
        g H₂ K₂ L₂ +
      ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, F h k l') *
          fwdDiff3 g H₂ K₂ l +
      ∑ k ∈ Finset.Ico K₁ K₂,
        (∑ h ∈ Finset.Icc H₁ H₂, ∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, F h k' l) *
          fwdDiff2 g H₂ k L₂ +
      ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ h ∈ Finset.Icc H₁ H₂, ∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, F h k' l') *
          fwdDiff2 (fwdDiff3 g) H₂ k l +
      ∑ h ∈ Finset.Ico H₁ H₂,
        (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, F h' k l) *
          fwdDiff1 g h K₂ L₂ +
      ∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, F h' k l') *
          fwdDiff1 (fwdDiff3 g) h K₂ l +
      ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂,
        (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, F h' k' l) *
          fwdDiff1 (fwdDiff2 g) h k L₂ +
      ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
        (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, F h' k' l') *
          fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l := by
  have h1 :
      ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F h k l * g h k l =
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          (∑ h ∈ Finset.Icc H₁ H₂, F h k l) * g H₂ k l +
        ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l := by
    have hswap :
        ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
            F h k l * g h k l =
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, ∑ h ∈ Finset.Icc H₁ H₂,
            F h k l * g h k l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ k ∈ Finset.Icc K₁ K₂, ∀ l ∈ Finset.Icc L₁ L₂,
        ∑ h ∈ Finset.Icc H₁ H₂, F h k l * g h k l =
          (∑ h ∈ Finset.Icc H₁ H₂, F h k l) * g H₂ k l +
          ∑ h ∈ Finset.Ico H₁ H₂,
            (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l :=
      fun k _ l _ => sum_Icc_1d_mul_eq hH (fun h => F h k l) (fun h => g h k l)
    have hsplit :
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, ∑ h ∈ Finset.Icc H₁ H₂,
            F h k l * g h k l =
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
            ((∑ h ∈ Finset.Icc H₁ H₂, F h k l) * g H₂ k l +
             ∑ h ∈ Finset.Ico H₁ H₂,
               (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l) :=
      Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hinner k hk l hl
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    calc
      ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, ∑ h ∈ Finset.Ico H₁ H₂,
          (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l
        = ∑ k ∈ Finset.Icc K₁ K₂, ∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Icc L₁ L₂,
            (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
            (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l := Finset.sum_comm
  have hcomm3 : ∀ (H' K' L' : ℕ),
      ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', ∑ h ∈ Finset.Icc H₁ H', F h k l =
        ∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F h k l := by
    intro H' K' L'
    calc
      ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', ∑ h ∈ Finset.Icc H₁ H', F h k l
        = ∑ k ∈ Finset.Icc K₁ K', ∑ h ∈ Finset.Icc H₁ H', ∑ l ∈ Finset.Icc L₁ L', F h k l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F h k l :=
          Finset.sum_comm
  rw [h1]
  have hfirst := sum_Icc_2d_mul_eq hK hL
    (fun k l => ∑ h ∈ Finset.Icc H₁ H₂, F h k l) (fun k l => g H₂ k l)
  rw [hfirst]
  have hsec :
      ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l =
        ∑ h ∈ Finset.Ico H₁ H₂,
          (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, F h' k l) *
            fwdDiff1 g h K₂ L₂ +
        ∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Ico L₁ L₂,
          (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, F h' k l') *
            fwdDiff1 (fwdDiff3 g) h K₂ l +
        ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂,
          (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, F h' k' l) *
            fwdDiff1 (fwdDiff2 g) h k L₂ +
        ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
          (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, F h' k' l') *
            fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l := by
    have hstep : ∀ h ∈ Finset.Ico H₁ H₂,
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
            (∑ h' ∈ Finset.Icc H₁ h, F h' k l) * fwdDiff1 g h k l =
          (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂, F h' k l) *
            fwdDiff1 g h K₂ L₂ +
          ∑ l ∈ Finset.Ico L₁ L₂,
            (∑ h' ∈ Finset.Icc H₁ h, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l' ∈ Finset.Icc L₁ l, F h' k l') *
              fwdDiff1 (fwdDiff3 g) h K₂ l +
          ∑ k ∈ Finset.Ico K₁ K₂,
            (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l ∈ Finset.Icc L₁ L₂, F h' k' l) *
              fwdDiff1 (fwdDiff2 g) h k L₂ +
          ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
            (∑ h' ∈ Finset.Icc H₁ h, ∑ k' ∈ Finset.Icc K₁ k, ∑ l' ∈ Finset.Icc L₁ l, F h' k' l') *
              fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l := by
      intro h _
      have h2 := sum_Icc_2d_mul_eq hK hL
        (fun k l => ∑ h' ∈ Finset.Icc H₁ h, F h' k l) (fun k l => fwdDiff1 g h k l)
      rw [h2]
      simp_rw [hcomm3]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun l _ => by
            unfold fwdDiff1 fwdDiff3; ring
        · refine Finset.sum_congr rfl fun k _ => by
            unfold fwdDiff1 fwdDiff2; ring
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          unfold fwdDiff1 fwdDiff2 fwdDiff3; ring
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_add_distrib]
  rw [hsec]
  simp_rw [hcomm3]
  have hd3 : ∀ l, g H₂ K₂ l - g H₂ K₂ (l + 1) = fwdDiff3 g H₂ K₂ l := fun _ => rfl
  have hd2 : ∀ k, g H₂ k L₂ - g H₂ (k + 1) L₂ = fwdDiff2 g H₂ k L₂ := fun _ => rfl
  have hd23 : ∀ k l,
      (g H₂ k l - g H₂ k (l + 1)) - (g H₂ (k + 1) l - g H₂ (k + 1) (l + 1)) =
        fwdDiff2 (fwdDiff3 g) H₂ k l := fun _ _ => rfl
  simp_rw [hd3, hd2, hd23]
  ring

private lemma norm_sub_le_of_hasDerivAt {f f' : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, ‖f' x‖ ≤ M) :
    ‖f a - f b‖ ≤ M * (b - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    hbound
    (Set.right_mem_Icc.mpr hab)
    (Set.left_mem_Icc.mpr hab)
  have hnorm : ‖a - b‖ = b - a := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  rwa [hnorm] at h

private lemma norm_diff2_le_of_hasDerivAt
    {G G₁ G₁₂ : ℝ → ℝ → ℂ} {a b c d M : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hG1 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => G t y) (G₁ x y) x)
    (hG12 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => G₁ x s) (G₁₂ x y) y)
    (hbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ‖G₁₂ x y‖ ≤ M) :
    ‖(G a c - G a d) - (G b c - G b d)‖ ≤ M * (b - a) * (d - c) := by
  have h := norm_sub_le_of_hasDerivAt (f := fun x => G x c - G x d)
    (f' := fun x => G₁ x c - G₁ x d) (M := M * (d - c)) hab
    (fun x hx => (hG1 x hx c (Set.left_mem_Icc.mpr hcd)).sub
      (hG1 x hx d (Set.right_mem_Icc.mpr hcd)))
    (fun x hx => norm_sub_le_of_hasDerivAt hcd (hG12 x hx) (hbound x hx))
  calc
    ‖(G a c - G a d) - (G b c - G b d)‖ ≤ M * (d - c) * (b - a) := h
    _ = M * (b - a) * (d - c) := by ring

private lemma norm_diff3_le_of_hasDerivAt
    {H H₁ H₁₂ H₁₂₃ : ℝ → ℝ → ℝ → ℂ} {a₁ b₁ a₂ b₂ a₃ b₃ M : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃)
    (hH1 : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      HasDerivAt (fun t => H t y z) (H₁ x y z) x)
    (hH12 : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      HasDerivAt (fun s => H₁ x s z) (H₁₂ x y z) y)
    (hH123 : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      HasDerivAt (fun r => H₁₂ x y r) (H₁₂₃ x y z) z)
    (hbound : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      ‖H₁₂₃ x y z‖ ≤ M) :
    ‖((H a₁ a₂ a₃ - H a₁ a₂ b₃) - (H a₁ b₂ a₃ - H a₁ b₂ b₃)) -
     ((H b₁ a₂ a₃ - H b₁ a₂ b₃) - (H b₁ b₂ a₃ - H b₁ b₂ b₃))‖ ≤
      M * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by
  have h := norm_sub_le_of_hasDerivAt
    (f := fun x => (H x a₂ a₃ - H x a₂ b₃) - (H x b₂ a₃ - H x b₂ b₃))
    (f' := fun x => (H₁ x a₂ a₃ - H₁ x a₂ b₃) - (H₁ x b₂ a₃ - H₁ x b₂ b₃))
    (M := M * (b₂ - a₂) * (b₃ - a₃)) h1
    (fun x hx =>
      ((hH1 x hx a₂ (Set.left_mem_Icc.mpr h2) a₃ (Set.left_mem_Icc.mpr h3)).sub
       (hH1 x hx a₂ (Set.left_mem_Icc.mpr h2) b₃ (Set.right_mem_Icc.mpr h3))).sub
      ((hH1 x hx b₂ (Set.right_mem_Icc.mpr h2) a₃ (Set.left_mem_Icc.mpr h3)).sub
       (hH1 x hx b₂ (Set.right_mem_Icc.mpr h2) b₃ (Set.right_mem_Icc.mpr h3))))
    (fun x hx => norm_diff2_le_of_hasDerivAt h2 h3 (hH12 x hx) (hH123 x hx) (hbound x hx))
  calc
    _ ≤ M * (b₂ - a₂) * (b₃ - a₃) * (b₁ - a₁) := h
    _ = M * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by ring

private noncomputable def phaseCoeff (θ : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)

private noncomputable def phaseFn (θ : ℝ) (u v w : ℝ) : ℂ :=
  Complex.exp (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ)))

private lemma phaseFn_eq_eC (θ u v w : ℝ) :
    phaseFn θ u v w = BettinChandee.eC (θ * u / (v * w)) := by
  unfold phaseFn phaseCoeff BettinChandee.eC
  congr 1
  push_cast
  ring

private lemma norm_phaseCoeff (θ : ℝ) : ‖phaseCoeff θ‖ = 2 * Real.pi * |θ| := by
  unfold phaseCoeff
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]

private lemma norm_phaseFn (θ u v w : ℝ) : ‖phaseFn θ u v w‖ = 1 := by
  rw [phaseFn_eq_eC, BettinChandee.norm_eC]

private lemma hasDerivAt_ofReal_complex (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_inv_ofReal_complex {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-(((x : ℂ)) ^ 2)⁻¹) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h := (hasDerivAt_ofReal_complex x).inv hxC
  rw [show -(((x : ℂ)) ^ 2)⁻¹ = -1 / ((x : ℂ)) ^ 2 by ring]
  exact h

private lemma hasDerivAt_phaseFn_u (θ u v w : ℝ) :
    HasDerivAt (fun t : ℝ => phaseFn θ t v w)
      ((phaseCoeff θ / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w) u := by
  have harg : HasDerivAt (fun t : ℝ => phaseCoeff θ * (t : ℂ) / ((v : ℂ) * (w : ℂ)))
      (phaseCoeff θ / ((v : ℂ) * (w : ℂ))) u := by
    have h1 := ((hasDerivAt_ofReal_complex u).const_mul (phaseCoeff θ)).div_const
      ((v : ℂ) * (w : ℂ))
    simpa [mul_one] using h1
  have hexp := harg.cexp
  simpa [phaseFn, mul_comm] using hexp

private lemma hasDerivAt_phaseFn_v (θ u v w : ℝ) (hv : v ≠ 0) :
    HasDerivAt (fun s : ℝ => phaseFn θ u s w)
      (-(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (w : ℂ))) * phaseFn θ u v w) v := by
  have hinv := hasDerivAt_inv_ofReal_complex hv
  have harg : HasDerivAt (fun s : ℝ => (phaseCoeff θ * (u : ℂ) / (w : ℂ)) * ((s : ℂ))⁻¹)
      ((phaseCoeff θ * (u : ℂ) / (w : ℂ)) * (-(((v : ℂ)) ^ 2)⁻¹)) v :=
    hinv.const_mul _
  have harg_eq : (fun s : ℝ => (phaseCoeff θ * (u : ℂ) / (w : ℂ)) * ((s : ℂ))⁻¹) =
      (fun s : ℝ => phaseCoeff θ * (u : ℂ) / ((s : ℂ) * (w : ℂ))) := by
    funext s; ring
  rw [harg_eq] at harg
  have hexp := harg.cexp
  have hder :
      phaseFn θ u v w * ((phaseCoeff θ * (u : ℂ) / (w : ℂ)) * (-(((v : ℂ)) ^ 2)⁻¹)) =
      -(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (w : ℂ))) * phaseFn θ u v w := by
    ring
  rw [← hder]
  exact hexp

private lemma hasDerivAt_phaseFn_w (θ u v w : ℝ) (hw : w ≠ 0) :
    HasDerivAt (fun r : ℝ => phaseFn θ u v r)
      (-(phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((w : ℂ) ^ 2))) * phaseFn θ u v w) w := by
  have h := hasDerivAt_phaseFn_v θ u w v hw
  have hfn : (fun r : ℝ => phaseFn θ u r v) = (fun r : ℝ => phaseFn θ u v r) := by
    funext r; unfold phaseFn; congr 1; ring
  have hval : phaseFn θ u w v = phaseFn θ u v w := by unfold phaseFn; congr 1; ring
  rw [hfn, hval] at h
  have hder :
      -(phaseCoeff θ * (u : ℂ) / (((w : ℂ) ^ 2) * (v : ℂ))) * phaseFn θ u v w =
      -(phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((w : ℂ) ^ 2))) * phaseFn θ u v w := by
    ring
  rw [← hder]
  exact h

private lemma hasDerivAt_phaseFn_uv (θ u v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun s : ℝ => (phaseCoeff θ / ((s : ℂ) * (w : ℂ))) * phaseFn θ u s w)
      (-(phaseCoeff θ / (((v : ℂ) ^ 2) * (w : ℂ))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w) v := by
  have h1 : HasDerivAt (fun s : ℝ => (phaseCoeff θ / (w : ℂ)) * ((s : ℂ))⁻¹)
      ((phaseCoeff θ / (w : ℂ)) * (-(((v : ℂ)) ^ 2)⁻¹)) v :=
    (hasDerivAt_inv_ofReal_complex hv).const_mul _
  have h1_eq : (fun s : ℝ => (phaseCoeff θ / (w : ℂ)) * ((s : ℂ))⁻¹) =
      (fun s : ℝ => phaseCoeff θ / ((s : ℂ) * (w : ℂ))) := by
    funext s; ring
  rw [h1_eq] at h1
  have hprod := h1.mul (hasDerivAt_phaseFn_v θ u v w hv)
  have hder :
      ((phaseCoeff θ / (w : ℂ)) * (-(((v : ℂ)) ^ 2)⁻¹)) * phaseFn θ u v w +
        (phaseCoeff θ / ((v : ℂ) * (w : ℂ))) *
          (-(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (w : ℂ))) * phaseFn θ u v w) =
      -(phaseCoeff θ / (((v : ℂ) ^ 2) * (w : ℂ))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w := by
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    field_simp [hvC, hwC]
    ring
  rw [← hder]
  exact hprod

private lemma hasDerivAt_phaseFn_uw (θ u v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun r : ℝ => (phaseCoeff θ / ((v : ℂ) * (r : ℂ))) * phaseFn θ u v r)
      (-(phaseCoeff θ / ((v : ℂ) * ((w : ℂ) ^ 2))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w) w := by
  have h := hasDerivAt_phaseFn_uv θ u w v hw hv
  have hfn : (fun r : ℝ => (phaseCoeff θ / ((r : ℂ) * (v : ℂ))) * phaseFn θ u r v) =
      (fun r : ℝ => (phaseCoeff θ / ((v : ℂ) * (r : ℂ))) * phaseFn θ u v r) := by
    funext r
    have hval : phaseFn θ u r v = phaseFn θ u v r := by unfold phaseFn; congr 1; ring
    rw [hval, mul_comm (r : ℂ) (v : ℂ)]
  have hval : phaseFn θ u w v = phaseFn θ u v w := by unfold phaseFn; congr 1; ring
  rw [hfn, hval] at h
  have hder :
      -(phaseCoeff θ / (((w : ℂ) ^ 2) * (v : ℂ))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((w : ℂ) * (v : ℂ))) * phaseFn θ u v w =
      -(phaseCoeff θ / ((v : ℂ) * ((w : ℂ) ^ 2))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w := by
    ring
  rw [← hder]
  exact h

private lemma hasDerivAt_phaseFn_vw (θ u v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun r : ℝ => -(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (r : ℂ))) * phaseFn θ u v r)
      ((phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w) w := by
  have h1 : HasDerivAt (fun r : ℝ => -(phaseCoeff θ * (u : ℂ) / ((v : ℂ) ^ 2)) * ((r : ℂ))⁻¹)
      (-(phaseCoeff θ * (u : ℂ) / ((v : ℂ) ^ 2)) * (-(((w : ℂ)) ^ 2)⁻¹)) w :=
    (hasDerivAt_inv_ofReal_complex hw).const_mul _
  have h1_eq : (fun r : ℝ => -(phaseCoeff θ * (u : ℂ) / ((v : ℂ) ^ 2)) * ((r : ℂ))⁻¹) =
      (fun r : ℝ => -(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (r : ℂ)))) := by
    funext r; ring
  rw [h1_eq] at h1
  have hprod := h1.mul (hasDerivAt_phaseFn_w θ u v w hw)
  have hder :
      (-(phaseCoeff θ * (u : ℂ) / ((v : ℂ) ^ 2)) * (-(((w : ℂ)) ^ 2)⁻¹)) * phaseFn θ u v w +
        (-(phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * (w : ℂ)))) *
          (-(phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((w : ℂ) ^ 2))) * phaseFn θ u v w) =
      (phaseCoeff θ * (u : ℂ) / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w := by
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    field_simp [hvC, hwC]
  rw [← hder]
  exact hprod

private lemma hasDerivAt_phaseFn_uvw (θ u v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    HasDerivAt
      (fun r : ℝ => -(phaseCoeff θ / (((v : ℂ) ^ 2) * (r : ℂ))) *
        (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (r : ℂ))) * phaseFn θ u v r)
      ((phaseCoeff θ / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
        (1 + 3 * (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) +
          (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) ^ 2) * phaseFn θ u v w) w := by
  have hinv := hasDerivAt_inv_ofReal_complex hw
  have h1 : HasDerivAt (fun r : ℝ => -(phaseCoeff θ / ((v : ℂ) ^ 2)) * ((r : ℂ))⁻¹)
      (-(phaseCoeff θ / ((v : ℂ) ^ 2)) * (-(((w : ℂ)) ^ 2)⁻¹)) w :=
    hinv.const_mul _
  have h1_eq : (fun r : ℝ => -(phaseCoeff θ / ((v : ℂ) ^ 2)) * ((r : ℂ))⁻¹) =
      (fun r : ℝ => -(phaseCoeff θ / (((v : ℂ) ^ 2) * (r : ℂ)))) := by
    funext r; ring
  rw [h1_eq] at h1
  have h2 : HasDerivAt (fun r : ℝ => (1 : ℂ) + (phaseCoeff θ * (u : ℂ) / (v : ℂ)) * ((r : ℂ))⁻¹)
      ((phaseCoeff θ * (u : ℂ) / (v : ℂ)) * (-(((w : ℂ)) ^ 2)⁻¹)) w :=
    (hinv.const_mul _).const_add (1 : ℂ)
  have h2_eq : (fun r : ℝ => (1 : ℂ) + (phaseCoeff θ * (u : ℂ) / (v : ℂ)) * ((r : ℂ))⁻¹) =
      (fun r : ℝ => (1 : ℂ) + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (r : ℂ))) := by
    funext r; ring
  rw [h2_eq] at h2
  have hprod := (h1.mul h2).mul (hasDerivAt_phaseFn_w θ u v w hw)
  have hder :
      ((-(phaseCoeff θ / ((v : ℂ) ^ 2)) * (-(((w : ℂ)) ^ 2)⁻¹)) *
          (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) +
        (-(phaseCoeff θ / (((v : ℂ) ^ 2) * (w : ℂ)))) *
          ((phaseCoeff θ * (u : ℂ) / (v : ℂ)) * (-(((w : ℂ)) ^ 2)⁻¹))) *
          phaseFn θ u v w +
        (-(phaseCoeff θ / (((v : ℂ) ^ 2) * (w : ℂ))) *
          (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ)))) *
          (-(phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((w : ℂ) ^ 2))) * phaseFn θ u v w) =
      (phaseCoeff θ / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
        (1 + 3 * (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) +
          (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) ^ 2) * phaseFn θ u v w := by
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    field_simp [hvC, hwC]
    ring
  rw [← hder]
  exact hprod

private lemma phaseArg_norm_le {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ (H₂ : ℝ)) (hv : (K₁ : ℝ) ≤ v) (hw : (L₁ : ℝ) ≤ w) :
    ‖phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))‖ ≤
      2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ)) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hv_pos : 0 < v := lt_of_lt_of_le hK1_pos hv
  have hw_pos : 0 < w := lt_of_lt_of_le hL1_pos hw
  have hC_nn : 0 ≤ 2 * Real.pi * |θ| := by positivity
  rw [norm_div, norm_mul, norm_mul, norm_phaseCoeff, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hu0, abs_of_pos hv_pos, abs_of_pos hw_pos]
  have hden : (K₁ : ℝ) * (L₁ : ℝ) ≤ v * w := mul_le_mul hv hw hL1_pos.le hv_pos.le
  calc
    2 * Real.pi * |θ| * u / (v * w) ≤ 2 * Real.pi * |θ| * (H₂ : ℝ) / (v * w) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hC_nn) (mul_nonneg hv_pos.le hw_pos.le)
    _ ≤ 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hK1_pos hL1_pos) hden

private lemma norm_fwdDiff1_phase {K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff1 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l‖ ≤
      2 * Real.pi * |θ| / ((K₁ : ℝ) * (L₁ : ℝ)) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hstep := norm_sub_le_of_hasDerivAt
    (f := fun u => phaseFn θ u (k : ℝ) (l : ℝ))
    (f' := fun u => (phaseCoeff θ / (((k : ℝ) : ℂ) * ((l : ℝ) : ℂ))) *
      phaseFn θ u (k : ℝ) (l : ℝ))
    (a := (h : ℝ)) (b := (h : ℝ) + 1) (M := 2 * Real.pi * |θ| / ((K₁ : ℝ) * (L₁ : ℝ)))
    (by linarith)
    (fun u _ => hasDerivAt_phaseFn_u θ u (k : ℝ) (l : ℝ))
    (fun u _ => by
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hK1_pos hk1
      have hl_pos : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le hL1_pos hl1
      rw [norm_mul, norm_phaseFn, mul_one, norm_div, norm_phaseCoeff, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hk_pos, abs_of_pos hl_pos]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hK1_pos hL1_pos)
        (mul_le_mul hk1 hl1 hL1_pos.le hk_pos.le))
  have hcast : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff1 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l =
      phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ ((h : ℝ) + 1) (k : ℝ) (l : ℝ) := by
    unfold fwdDiff1; dsimp only; rw [phaseFn_eq_eC, phaseFn_eq_eC, hcast]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff2_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh : h ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff2 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l‖ ≤
      2 * Real.pi * |θ| * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have hh2 : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hh
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hstep := norm_sub_le_of_hasDerivAt
    (f := fun v => phaseFn θ (h : ℝ) v (l : ℝ))
    (f' := fun v => -(phaseCoeff θ * ((h : ℝ) : ℂ) / (((v : ℂ) ^ 2) * ((l : ℝ) : ℂ))) *
      phaseFn θ (h : ℝ) v (l : ℝ))
    (a := (k : ℝ)) (b := (k : ℝ) + 1)
    (M := 2 * Real.pi * |θ| * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)))
    (by linarith)
    (fun v hv => hasDerivAt_phaseFn_v θ (h : ℝ) v (l : ℝ) (by linarith [hv.1]))
    (fun v hv => by
      have hv1 : (K₁ : ℝ) ≤ v := hk1.trans hv.1
      have hv_pos : 0 < v := lt_of_lt_of_le hK1_pos hv1
      have hl_pos : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le hL1_pos hl1
      rw [norm_mul, norm_phaseFn, mul_one, norm_neg, norm_div, norm_mul, norm_mul, norm_pow,
        norm_phaseCoeff, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh0, abs_of_pos hv_pos, abs_of_pos hl_pos]
      have hsq : (K₁ : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh2 (by positivity))
        (by positivity) (mul_le_mul hsq hl1 hL1_pos.le (sq_nonneg v)))
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff2 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l =
      phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) ((k : ℝ) + 1) (l : ℝ) := by
    unfold fwdDiff2; dsimp only; rw [phaseFn_eq_eC, phaseFn_eq_eC, hcast]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff3_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh : h ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff3 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l‖ ≤
      2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have hh2 : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hh
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hstep := norm_sub_le_of_hasDerivAt
    (f := fun w => phaseFn θ (h : ℝ) (k : ℝ) w)
    (f' := fun w => -(phaseCoeff θ * ((h : ℝ) : ℂ) / (((k : ℝ) : ℂ) * ((w : ℂ) ^ 2))) *
      phaseFn θ (h : ℝ) (k : ℝ) w)
    (a := (l : ℝ)) (b := (l : ℝ) + 1)
    (M := 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)))
    (by linarith)
    (fun w hw => hasDerivAt_phaseFn_w θ (h : ℝ) (k : ℝ) w (by linarith [hw.1]))
    (fun w hw => by
      have hw1 : (L₁ : ℝ) ≤ w := hl1.trans hw.1
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hK1_pos hk1
      have hw_pos : 0 < w := lt_of_lt_of_le hL1_pos hw1
      rw [norm_mul, norm_phaseFn, mul_one, norm_neg, norm_div, norm_mul, norm_mul, norm_pow,
        norm_phaseCoeff, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh0, abs_of_pos hk_pos, abs_of_pos hw_pos]
      have hsq : (L₁ : ℝ) ^ 2 ≤ w ^ 2 := by nlinarith
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh2 (by positivity))
        (by positivity) (mul_le_mul hk1 hsq (sq_nonneg (L₁ : ℝ)) hk_pos.le))
  have hcast : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff3 (fun h' k' l' => BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))) h k l =
      phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) (k : ℝ) ((l : ℝ) + 1) := by
    unfold fwdDiff3; dsimp only; rw [phaseFn_eq_eC, phaseFn_eq_eC, hcast]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff12_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh2 : h + 1 ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff1 (fwdDiff2 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l‖ ≤
      2 * Real.pi * |θ| / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) *
        (1 + 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh2R : (h : ℝ) + 1 ≤ (H₂ : ℝ) := by exact_mod_cast hh2
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le hL1_pos hl1
  set Λ : ℝ := 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))
  have hstep := norm_diff2_le_of_hasDerivAt
    (G := fun u v => phaseFn θ u v (l : ℝ))
    (G₁ := fun u v => (phaseCoeff θ / ((v : ℂ) * ((l : ℝ) : ℂ))) * phaseFn θ u v (l : ℝ))
    (G₁₂ := fun u v => -(phaseCoeff θ / (((v : ℂ) ^ 2) * ((l : ℝ) : ℂ))) *
      (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((l : ℝ) : ℂ))) * phaseFn θ u v (l : ℝ))
    (a := (h : ℝ)) (b := (h : ℝ) + 1) (c := (k : ℝ)) (d := (k : ℝ) + 1)
    (M := 2 * Real.pi * |θ| / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) * (1 + Λ))
    (by linarith) (by linarith)
    (fun u _ v _ => hasDerivAt_phaseFn_u θ u v (l : ℝ))
    (fun u _ v hv => hasDerivAt_phaseFn_uv θ u v (l : ℝ) (by linarith [hv.1]) hl_pos.ne')
    (fun u hu v hv => by
      have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg h) hu.1
      have hu2 : u ≤ (H₂ : ℝ) := hu.2.trans hh2R
      have hv1 : (K₁ : ℝ) ≤ v := hk1.trans hv.1
      have hv_pos : 0 < v := lt_of_lt_of_le hK1_pos hv1
      rw [norm_mul, norm_phaseFn, mul_one, norm_mul, norm_neg, norm_div, norm_mul, norm_pow,
        norm_phaseCoeff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hv_pos, abs_of_pos hl_pos]
      have h1 : 2 * Real.pi * |θ| / (v ^ 2 * (l : ℝ)) ≤
          2 * Real.pi * |θ| / ((K₁ : ℝ) ^ 2 * (L₁ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (by nlinarith) hl1 hL1_pos.le (sq_nonneg v))
      have h2 : ‖(1 : ℂ) + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((l : ℝ) : ℂ))‖ ≤ 1 + Λ := by
        have htri := norm_add_le (1 : ℂ) (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * ((l : ℝ) : ℂ)))
        rw [norm_one] at htri
        have harg := phaseArg_norm_le (H₂ := H₂) hK₁ hL₁ θ hu0 hu2 hv1 hl1
        linarith only [htri, harg]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hch : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; ring
  have hck : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff1 (fwdDiff2 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l =
      (phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) ((k : ℝ) + 1) (l : ℝ)) -
      (phaseFn θ ((h : ℝ) + 1) (k : ℝ) (l : ℝ) - phaseFn θ ((h : ℝ) + 1) ((k : ℝ) + 1) (l : ℝ)) := by
    unfold fwdDiff1 fwdDiff2; simp_rw [phaseFn_eq_eC, hch, hck]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff13_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh2 : h + 1 ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff1 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l‖ ≤
      2 * Real.pi * |θ| / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) *
        (1 + 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh2R : (h : ℝ) + 1 ≤ (H₂ : ℝ) := by exact_mod_cast hh2
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hK1_pos hk1
  set Λ : ℝ := 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))
  have hstep := norm_diff2_le_of_hasDerivAt
    (G := fun u w => phaseFn θ u (k : ℝ) w)
    (G₁ := fun u w => (phaseCoeff θ / (((k : ℝ) : ℂ) * (w : ℂ))) * phaseFn θ u (k : ℝ) w)
    (G₁₂ := fun u w => -(phaseCoeff θ / (((k : ℝ) : ℂ) * ((w : ℂ) ^ 2))) *
      (1 + phaseCoeff θ * (u : ℂ) / (((k : ℝ) : ℂ) * (w : ℂ))) * phaseFn θ u (k : ℝ) w)
    (a := (h : ℝ)) (b := (h : ℝ) + 1) (c := (l : ℝ)) (d := (l : ℝ) + 1)
    (M := 2 * Real.pi * |θ| / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))
    (by linarith) (by linarith)
    (fun u _ w _ => hasDerivAt_phaseFn_u θ u (k : ℝ) w)
    (fun u _ w hw => hasDerivAt_phaseFn_uw θ u (k : ℝ) w hk_pos.ne' (by linarith [hw.1]))
    (fun u hu w hw => by
      have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg h) hu.1
      have hu2 : u ≤ (H₂ : ℝ) := hu.2.trans hh2R
      have hw1 : (L₁ : ℝ) ≤ w := hl1.trans hw.1
      have hw_pos : 0 < w := lt_of_lt_of_le hL1_pos hw1
      rw [norm_mul, norm_phaseFn, mul_one, norm_mul, norm_neg, norm_div, norm_mul, norm_pow,
        norm_phaseCoeff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hk_pos, abs_of_pos hw_pos]
      have h1 : 2 * Real.pi * |θ| / ((k : ℝ) * w ^ 2) ≤
          2 * Real.pi * |θ| / ((K₁ : ℝ) * (L₁ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hk1 (by nlinarith) (sq_nonneg (L₁ : ℝ)) hk_pos.le)
      have h2 : ‖(1 : ℂ) + phaseCoeff θ * (u : ℂ) / (((k : ℝ) : ℂ) * (w : ℂ))‖ ≤ 1 + Λ := by
        have htri := norm_add_le (1 : ℂ) (phaseCoeff θ * (u : ℂ) / (((k : ℝ) : ℂ) * (w : ℂ)))
        rw [norm_one] at htri
        have harg := phaseArg_norm_le (H₂ := H₂) hK₁ hL₁ θ hu0 hu2 hk1 hw1
        linarith only [htri, harg]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hch : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; ring
  have hcl : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff1 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l =
      (phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) (k : ℝ) ((l : ℝ) + 1)) -
      (phaseFn θ ((h : ℝ) + 1) (k : ℝ) (l : ℝ) - phaseFn θ ((h : ℝ) + 1) (k : ℝ) ((l : ℝ) + 1)) := by
    unfold fwdDiff1 fwdDiff3; simp_rw [phaseFn_eq_eC, hch, hcl]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff23_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh : h ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff2 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l‖ ≤
      2 * Real.pi * |θ| * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) *
        (1 + 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have hh2 : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hh
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set Λ : ℝ := 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))
  have hstep := norm_diff2_le_of_hasDerivAt
    (G := fun v w => phaseFn θ (h : ℝ) v w)
    (G₁ := fun v w => -(phaseCoeff θ * ((h : ℝ) : ℂ) / (((v : ℂ) ^ 2) * (w : ℂ))) *
      phaseFn θ (h : ℝ) v w)
    (G₁₂ := fun v w => (phaseCoeff θ * ((h : ℝ) : ℂ) / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
      (1 + phaseCoeff θ * ((h : ℝ) : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ (h : ℝ) v w)
    (a := (k : ℝ)) (b := (k : ℝ) + 1) (c := (l : ℝ)) (d := (l : ℝ) + 1)
    (M := 2 * Real.pi * |θ| * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))
    (by linarith) (by linarith)
    (fun v hv w _ => hasDerivAt_phaseFn_v θ (h : ℝ) v w (by linarith [hv.1]))
    (fun v hv w hw => hasDerivAt_phaseFn_vw θ (h : ℝ) v w (by linarith [hv.1]) (by linarith [hw.1]))
    (fun v hv w hw => by
      have hv1 : (K₁ : ℝ) ≤ v := hk1.trans hv.1
      have hw1 : (L₁ : ℝ) ≤ w := hl1.trans hw.1
      have hv_pos : 0 < v := lt_of_lt_of_le hK1_pos hv1
      have hw_pos : 0 < w := lt_of_lt_of_le hL1_pos hw1
      rw [norm_mul, norm_phaseFn, mul_one, norm_mul, norm_div, norm_mul, norm_mul,
        norm_pow, norm_pow, norm_phaseCoeff, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh0, abs_of_pos hv_pos, abs_of_pos hw_pos]
      have h1 : 2 * Real.pi * |θ| * (h : ℝ) / (v ^ 2 * w ^ 2) ≤
          2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) ^ 2 * (L₁ : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh2 (by positivity))
          (by positivity) (mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg (L₁ : ℝ)) (sq_nonneg v))
      have h2 : ‖(1 : ℂ) + phaseCoeff θ * ((h : ℝ) : ℂ) / ((v : ℂ) * (w : ℂ))‖ ≤ 1 + Λ := by
        have htri := norm_add_le (1 : ℂ) (phaseCoeff θ * ((h : ℝ) : ℂ) / ((v : ℂ) * (w : ℂ)))
        rw [norm_one] at htri
        have harg := phaseArg_norm_le (H₂ := H₂) hK₁ hL₁ θ hh0 hh2 hv1 hw1
        linarith only [htri, harg]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hck : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcl : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff2 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ))))) h k l =
      (phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) (k : ℝ) ((l : ℝ) + 1)) -
      (phaseFn θ (h : ℝ) ((k : ℝ) + 1) (l : ℝ) - phaseFn θ (h : ℝ) ((k : ℝ) + 1) ((l : ℝ) + 1)) := by
    unfold fwdDiff2 fwdDiff3; simp_rw [phaseFn_eq_eC, hck, hcl]
  rw [heq]; linarith only [hstep]

private lemma norm_fwdDiff123_phase {H₂ K₁ L₁ : ℕ} (hK₁ : 1 ≤ K₁) (hL₁ : 1 ≤ L₁) (θ : ℝ)
    {h k l : ℕ} (hh2 : h + 1 ≤ H₂) (hk : K₁ ≤ k) (hl : L₁ ≤ l) :
    ‖fwdDiff1 (fwdDiff2 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))))) h k l‖ ≤
      2 * Real.pi * |θ| / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) *
        (1 + 3 * (2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) +
          (2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) ^ 2) := by
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hh2R : (h : ℝ) + 1 ≤ (H₂ : ℝ) := by exact_mod_cast hh2
  have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : (L₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set Λ : ℝ := 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))
  have hstep := norm_diff3_le_of_hasDerivAt
    (H := fun u v w => phaseFn θ u v w)
    (H₁ := fun u v w => (phaseCoeff θ / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w)
    (H₁₂ := fun u v w => -(phaseCoeff θ / (((v : ℂ) ^ 2) * (w : ℂ))) *
      (1 + phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) * phaseFn θ u v w)
    (H₁₂₃ := fun u v w => (phaseCoeff θ / (((v : ℂ) ^ 2) * ((w : ℂ) ^ 2))) *
      (1 + 3 * (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) +
        (phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))) ^ 2) * phaseFn θ u v w)
    (a₁ := (h : ℝ)) (b₁ := (h : ℝ) + 1)
    (a₂ := (k : ℝ)) (b₂ := (k : ℝ) + 1)
    (a₃ := (l : ℝ)) (b₃ := (l : ℝ) + 1)
    (M := 2 * Real.pi * |θ| / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + 3 * Λ + Λ ^ 2))
    (by linarith) (by linarith) (by linarith)
    (fun u _ v _ w _ => hasDerivAt_phaseFn_u θ u v w)
    (fun u _ v hv w hw => hasDerivAt_phaseFn_uv θ u v w (by linarith [hv.1]) (by linarith [hw.1]))
    (fun u _ v hv w hw => hasDerivAt_phaseFn_uvw θ u v w (by linarith [hv.1]) (by linarith [hw.1]))
    (fun u hu v hv w hw => by
      have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg h) hu.1
      have hu2 : u ≤ (H₂ : ℝ) := hu.2.trans hh2R
      have hv1 : (K₁ : ℝ) ≤ v := hk1.trans hv.1
      have hw1 : (L₁ : ℝ) ≤ w := hl1.trans hw.1
      have hv_pos : 0 < v := lt_of_lt_of_le hK1_pos hv1
      have hw_pos : 0 < w := lt_of_lt_of_le hL1_pos hw1
      rw [norm_mul, norm_phaseFn, mul_one, norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
        norm_phaseCoeff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hv_pos, abs_of_pos hw_pos]
      have h1 : 2 * Real.pi * |θ| / (v ^ 2 * w ^ 2) ≤
          2 * Real.pi * |θ| / ((K₁ : ℝ) ^ 2 * (L₁ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg (L₁ : ℝ)) (sq_nonneg v))
      set z : ℂ := phaseCoeff θ * (u : ℂ) / ((v : ℂ) * (w : ℂ))
      have hz : ‖z‖ ≤ Λ := phaseArg_norm_le (H₂ := H₂) hK₁ hL₁ θ hu0 hu2 hv1 hw1
      have h2 : ‖(1 : ℂ) + 3 * z + z ^ 2‖ ≤ 1 + 3 * Λ + Λ ^ 2 := by
        have htri1 : ‖(1 : ℂ) + 3 * z + z ^ 2‖ ≤ ‖(1 : ℂ) + 3 * z‖ + ‖z ^ 2‖ := norm_add_le _ _
        have htri2 : ‖(1 : ℂ) + 3 * z‖ ≤ ‖(1 : ℂ)‖ + ‖(3 : ℂ) * z‖ := norm_add_le _ _
        rw [norm_pow] at htri1
        rw [norm_one, norm_mul, Complex.norm_ofNat] at htri2
        have hzsq : ‖z‖ ^ 2 ≤ Λ ^ 2 := by nlinarith [norm_nonneg z]
        linarith only [htri1, htri2, hz, hzsq]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hch : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; ring
  have hck : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcl : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have heq : fwdDiff1 (fwdDiff2 (fwdDiff3 (fun h' k' l' =>
        BettinChandee.eC (θ * (h' : ℝ) / ((k' : ℝ) * (l' : ℝ)))))) h k l =
      ((phaseFn θ (h : ℝ) (k : ℝ) (l : ℝ) - phaseFn θ (h : ℝ) (k : ℝ) ((l : ℝ) + 1)) -
       (phaseFn θ (h : ℝ) ((k : ℝ) + 1) (l : ℝ) - phaseFn θ (h : ℝ) ((k : ℝ) + 1) ((l : ℝ) + 1))) -
      ((phaseFn θ ((h : ℝ) + 1) (k : ℝ) (l : ℝ) - phaseFn θ ((h : ℝ) + 1) (k : ℝ) ((l : ℝ) + 1)) -
       (phaseFn θ ((h : ℝ) + 1) ((k : ℝ) + 1) (l : ℝ) - phaseFn θ ((h : ℝ) + 1) ((k : ℝ) + 1) ((l : ℝ) + 1))) := by
    unfold fwdDiff1 fwdDiff2 fwdDiff3; simp_rw [phaseFn_eq_eC, hch, hck, hcl]
  rw [heq]; linarith only [hstep]

theorem abel_3d_eC_dyadic
    {H₁ H₂ K₁ K₂ L₁ L₂ : ℕ}
    (hH₁ : 1 ≤ H₁) (hH : H₁ ≤ H₂)
    (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK2 : K₂ ≤ 2 * K₁)
    (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (hL2 : L₂ ≤ 2 * L₁)
    (θ : ℝ) (F : ℕ → ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hsub : ∀ H' ∈ Finset.Icc H₁ H₂, ∀ K' ∈ Finset.Icc K₁ K₂, ∀ L' ∈ Finset.Icc L₁ L₂,
      ‖∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F h k l‖ ≤ B) :
    ‖∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
        F h k l * BettinChandee.eC (θ * (h : ℝ) / ((k : ℝ) * (l : ℝ)))‖ ≤
      64 * (1 + 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) ^ 3 * B := by
  let g : ℕ → ℕ → ℕ → ℂ := fun h k l =>
    BettinChandee.eC (θ * (h : ℝ) / ((k : ℝ) * (l : ℝ)))
  let S : ℕ → ℕ → ℕ → ℂ := fun H' K' L' =>
    ∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F h k l
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := by exact_mod_cast (by omega : 0 < H₂)
  set C : ℝ := 2 * Real.pi * |θ|
  set Λ : ℝ := C * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hcardH : ((Finset.Ico H₁ H₂).card : ℝ) ≤ (H₂ : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (Nat.sub_le H₂ H₁)
  have hcardK : ((Finset.Ico K₁ K₂).card : ℝ) ≤ (K₁ : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : K₂ - K₁ ≤ K₁)
  have hcardL : ((Finset.Ico L₁ L₂).card : ℝ) ≤ (L₁ : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : L₂ - L₁ ≤ L₁)
  have hS : ∀ {H' K' L' : ℕ},
      H' ∈ Finset.Icc H₁ H₂ → K' ∈ Finset.Icc K₁ K₂ → L' ∈ Finset.Icc L₁ L₂ →
      ‖S H' K' L'‖ ≤ B := fun h1 h2 h3 => hsub _ h1 _ h2 _ h3
  have hH2_mem : H₂ ∈ Finset.Icc H₁ H₂ := Finset.mem_Icc.mpr ⟨hH, le_rfl⟩
  have hK2_mem : K₂ ∈ Finset.Icc K₁ K₂ := Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
  have hL2_mem : L₂ ∈ Finset.Icc L₁ L₂ := Finset.mem_Icc.mpr ⟨hL, le_rfl⟩
  have hIco_sub : ∀ {A C' x : ℕ}, x ∈ Finset.Ico A C' → x ∈ Finset.Icc A C' := by
    intro A C' x hx
    have h' := Finset.mem_Ico.mp hx
    exact Finset.mem_Icc.mpr ⟨h'.1, h'.2.le⟩
  have hT0 : ‖S H₂ K₂ L₂ * g H₂ K₂ L₂‖ ≤ 1 * B := by
    rw [norm_mul, show ‖g H₂ K₂ L₂‖ = 1 from BettinChandee.norm_eC _, mul_one, one_mul]
    exact hS hH2_mem hK2_mem hL2_mem
  have hT3 : ‖∑ l ∈ Finset.Ico L₁ L₂, S H₂ K₂ l * fwdDiff3 g H₂ K₂ l‖ ≤ Λ * B := by
    calc
      _ ≤ ∑ l ∈ Finset.Ico L₁ L₂, ‖S H₂ K₂ l * fwdDiff3 g H₂ K₂ l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.Ico L₁ L₂, B * (C * (H₂ : ℝ) / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul (hS hH2_mem hK2_mem (hIco_sub hl))
            (norm_fwdDiff3_phase hK₁ hL₁ θ le_rfl hK (Finset.mem_Ico.mp hl).1)
            (norm_nonneg _) hB
      _ = ((Finset.Ico L₁ L₂).card : ℝ) * (B * (C * (H₂ : ℝ) / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L₁ : ℝ) * (B * (C * (H₂ : ℝ) / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)))) :=
          mul_le_mul_of_nonneg_right hcardL (by positivity)
      _ = Λ * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT2 : ‖∑ k ∈ Finset.Ico K₁ K₂, S H₂ k L₂ * fwdDiff2 g H₂ k L₂‖ ≤ Λ * B := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico K₁ K₂, ‖S H₂ k L₂ * fwdDiff2 g H₂ k L₂‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₁ K₂, B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul]
          exact mul_le_mul (hS hH2_mem (hIco_sub hk) hL2_mem)
            (norm_fwdDiff2_phase hK₁ hL₁ θ le_rfl (Finset.mem_Ico.mp hk).1 hL)
            (norm_nonneg _) hB
      _ = ((Finset.Ico K₁ K₂).card : ℝ) * (B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₁ : ℝ) * (B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcardK (by positivity)
      _ = Λ * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT23 : ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
      S H₂ k l * fwdDiff2 (fwdDiff3 g) H₂ k l‖ ≤ (Λ * (1 + Λ)) * B := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
            ‖S H₂ k l * fwdDiff2 (fwdDiff3 g) H₂ k l‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _k ∈ Finset.Ico K₁ K₂, ∑ _l ∈ Finset.Ico L₁ L₂,
            B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + Λ)) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul (hS hH2_mem (hIco_sub hk) (hIco_sub hl))
            (norm_fwdDiff23_phase hK₁ hL₁ θ le_rfl (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hl).1)
            (norm_nonneg _) hB
      _ = ((Finset.Ico K₁ K₂).card : ℝ) * ((Finset.Ico L₁ L₂).card : ℝ) *
            (B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (K₁ : ℝ) * (L₁ : ℝ) *
            (B * (C * (H₂ : ℝ) / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcardK hcardL (Nat.cast_nonneg _) hK1_pos.le) (by positivity)
      _ = (Λ * (1 + Λ)) * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT1 : ‖∑ h ∈ Finset.Ico H₁ H₂, S h K₂ L₂ * fwdDiff1 g h K₂ L₂‖ ≤ Λ * B := by
    calc
      _ ≤ ∑ h ∈ Finset.Ico H₁ H₂, ‖S h K₂ L₂ * fwdDiff1 g h K₂ L₂‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Finset.Ico H₁ H₂, B * (C / ((K₁ : ℝ) * (L₁ : ℝ))) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [norm_mul]
          exact mul_le_mul (hS (hIco_sub hh) hK2_mem hL2_mem)
            (norm_fwdDiff1_phase hK₁ hL₁ θ hK hL) (norm_nonneg _) hB
      _ = ((Finset.Ico H₁ H₂).card : ℝ) * (B * (C / ((K₁ : ℝ) * (L₁ : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H₂ : ℝ) * (B * (C / ((K₁ : ℝ) * (L₁ : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcardH (by positivity)
      _ = Λ * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT13 : ‖∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Ico L₁ L₂,
      S h K₂ l * fwdDiff1 (fwdDiff3 g) h K₂ l‖ ≤ (Λ * (1 + Λ)) * B := by
    calc
      _ ≤ ∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Ico L₁ L₂,
            ‖S h K₂ l * fwdDiff1 (fwdDiff3 g) h K₂ l‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _h ∈ Finset.Ico H₁ H₂, ∑ _l ∈ Finset.Ico L₁ L₂,
            B * (C / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) * (1 + Λ)) := by
          refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul (hS (hIco_sub hh) hK2_mem (hIco_sub hl))
            (norm_fwdDiff13_phase hK₁ hL₁ θ (Finset.mem_Ico.mp hh).2 hK (Finset.mem_Ico.mp hl).1)
            (norm_nonneg _) hB
      _ = ((Finset.Ico H₁ H₂).card : ℝ) * ((Finset.Ico L₁ L₂).card : ℝ) *
            (B * (C / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (H₂ : ℝ) * (L₁ : ℝ) *
            (B * (C / ((K₁ : ℝ) * ((L₁ : ℝ) ^ 2)) * (1 + Λ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcardH hcardL (Nat.cast_nonneg _) hH2_pos.le) (by positivity)
      _ = (Λ * (1 + Λ)) * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT12 : ‖∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂,
      S h k L₂ * fwdDiff1 (fwdDiff2 g) h k L₂‖ ≤ (Λ * (1 + Λ)) * B := by
    calc
      _ ≤ ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂,
            ‖S h k L₂ * fwdDiff1 (fwdDiff2 g) h k L₂‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _h ∈ Finset.Ico H₁ H₂, ∑ _k ∈ Finset.Ico K₁ K₂,
            B * (C / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) * (1 + Λ)) := by
          refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul]
          exact mul_le_mul (hS (hIco_sub hh) (hIco_sub hk) hL2_mem)
            (norm_fwdDiff12_phase hK₁ hL₁ θ (Finset.mem_Ico.mp hh).2 (Finset.mem_Ico.mp hk).1 hL)
            (norm_nonneg _) hB
      _ = ((Finset.Ico H₁ H₂).card : ℝ) * ((Finset.Ico K₁ K₂).card : ℝ) *
            (B * (C / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) * (1 + Λ))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (H₂ : ℝ) * (K₁ : ℝ) *
            (B * (C / (((K₁ : ℝ) ^ 2) * (L₁ : ℝ)) * (1 + Λ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcardH hcardK (Nat.cast_nonneg _) hH2_pos.le) (by positivity)
      _ = (Λ * (1 + Λ)) * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hT123 : ‖∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
      S h k l * fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l‖ ≤ (Λ * (1 + 3 * Λ + Λ ^ 2)) * B := by
    calc
      _ ≤ ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
            ‖S h k l * fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _h ∈ Finset.Ico H₁ H₂, ∑ _k ∈ Finset.Ico K₁ K₂, ∑ _l ∈ Finset.Ico L₁ L₂,
            B * (C / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + 3 * Λ + Λ ^ 2)) := by
          refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk =>
            Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul (hS (hIco_sub hh) (hIco_sub hk) (hIco_sub hl))
            (norm_fwdDiff123_phase hK₁ hL₁ θ (Finset.mem_Ico.mp hh).2
              (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hl).1)
            (norm_nonneg _) hB
      _ = ((Finset.Ico H₁ H₂).card : ℝ) * ((Finset.Ico K₁ K₂).card : ℝ) *
            ((Finset.Ico L₁ L₂).card : ℝ) *
            (B * (C / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + 3 * Λ + Λ ^ 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (H₂ : ℝ) * (K₁ : ℝ) * (L₁ : ℝ) *
            (B * (C / (((K₁ : ℝ) ^ 2) * ((L₁ : ℝ) ^ 2)) * (1 + 3 * Λ + Λ ^ 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hcardH hcardK (Nat.cast_nonneg _) hH2_pos.le)
              hcardL (Nat.cast_nonneg _) (mul_nonneg hH2_pos.le hK1_pos.le))
            (by positivity)
      _ = (Λ * (1 + 3 * Λ + Λ ^ 2)) * B := by dsimp [Λ]; field_simp [hK1_pos.ne', hL1_pos.ne']
  have hmain := sum_Icc_3d_mul_eq hH hK hL F g
  change ‖∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
      F h k l * g h k l‖ ≤ 64 * (1 + Λ) ^ 3 * B
  rw [hmain]
  have hpoly : (1 + Λ + Λ + Λ * (1 + Λ) + Λ + Λ * (1 + Λ) + Λ * (1 + Λ) +
      Λ * (1 + 3 * Λ + Λ ^ 2)) ≤ 64 * (1 + Λ) ^ 3 := by
    nlinarith [sq_nonneg Λ, pow_nonneg hΛ_nn 3]
  set A0 := S H₂ K₂ L₂ * g H₂ K₂ L₂
  set A3 := ∑ l ∈ Finset.Ico L₁ L₂, S H₂ K₂ l * fwdDiff3 g H₂ K₂ l
  set A2 := ∑ k ∈ Finset.Ico K₁ K₂, S H₂ k L₂ * fwdDiff2 g H₂ k L₂
  set A23 := ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂, S H₂ k l * fwdDiff2 (fwdDiff3 g) H₂ k l
  set A1 := ∑ h ∈ Finset.Ico H₁ H₂, S h K₂ L₂ * fwdDiff1 g h K₂ L₂
  set A13 := ∑ h ∈ Finset.Ico H₁ H₂, ∑ l ∈ Finset.Ico L₁ L₂, S h K₂ l * fwdDiff1 (fwdDiff3 g) h K₂ l
  set A12 := ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, S h k L₂ * fwdDiff1 (fwdDiff2 g) h k L₂
  set A123 := ∑ h ∈ Finset.Ico H₁ H₂, ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ Finset.Ico L₁ L₂,
    S h k l * fwdDiff1 (fwdDiff2 (fwdDiff3 g)) h k l
  have htri : ‖A0 + A3 + A2 + A23 + A1 + A13 + A12 + A123‖ ≤
      (1 + Λ + Λ + Λ * (1 + Λ) + Λ + Λ * (1 + Λ) + Λ * (1 + Λ) +
        Λ * (1 + 3 * Λ + Λ ^ 2)) * B := by
    have h1 := norm_add_le (A0 + A3 + A2 + A23 + A1 + A13 + A12) A123
    have h2 := norm_add_le (A0 + A3 + A2 + A23 + A1 + A13) A12
    have h3 := norm_add_le (A0 + A3 + A2 + A23 + A1) A13
    have h4 := norm_add_le (A0 + A3 + A2 + A23) A1
    have h5 := norm_add_le (A0 + A3 + A2) A23
    have h6 := norm_add_le (A0 + A3) A2
    have h7 := norm_add_le A0 A3
    linarith only [h1, h2, h3, h4, h5, h6, h7, hT0, hT3, hT2, hT23, hT1, hT13, hT12, hT123]
  exact htri.trans (mul_le_mul_of_nonneg_right hpoly hB)

theorem abel_3d_eC_dyadic_signed
    {H₁ H₂ K₁ K₂ L₁ L₂ : ℕ}
    (hH₁ : 1 ≤ H₁) (hH : H₁ ≤ H₂)
    (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK2 : K₂ ≤ 2 * K₁)
    (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (hL2 : L₂ ≤ 2 * L₁)
    (θ : ℝ) (F : ℤ → ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hpos : ∀ H' ∈ Finset.Icc H₁ H₂, ∀ K' ∈ Finset.Icc K₁ K₂, ∀ L' ∈ Finset.Icc L₁ L₂,
      ‖∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F (h : ℤ) k l‖ ≤ B)
    (hneg : ∀ H' ∈ Finset.Icc H₁ H₂, ∀ K' ∈ Finset.Icc K₁ K₂, ∀ L' ∈ Finset.Icc L₁ L₂,
      ‖∑ h ∈ Finset.Icc H₁ H', ∑ k ∈ Finset.Icc K₁ K', ∑ l ∈ Finset.Icc L₁ L', F (-(h : ℤ)) k l‖ ≤ B) :
    ‖∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).filter (fun h => H₁ ≤ h.natAbs),
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F h k l * BettinChandee.eC (θ * (h : ℝ) / ((k : ℝ) * (l : ℝ)))‖ ≤
      128 * (1 + 2 * Real.pi * |θ| * (H₂ : ℝ) / ((K₁ : ℝ) * (L₁ : ℝ))) ^ 3 * B := by
  have hpart : (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).filter (fun h => H₁ ≤ h.natAbs) =
      (Finset.Icc H₁ H₂).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.Icc H₁ H₂).image (fun n : ℕ => -(n : ℤ)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, habs⟩
      by_cases hp : 0 ≤ h
      · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;>
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Icc H₁ H₂).image (fun n : ℕ => (n : ℤ)))
      ((Finset.Icc H₁ H₂).image (fun n : ℕ => -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro h hp hn
    obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨n2, hn2, heq⟩ := Finset.mem_image.mp hn
    have := (Finset.mem_Icc.mp hn1).1
    have := (Finset.mem_Icc.mp hn2).1
    omega
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]
  have hb1 := abel_3d_eC_dyadic hH₁ hH hK₁ hK hK2 hL₁ hL hL2 θ
    (fun h k l => F (h : ℤ) k l) hB hpos
  have hb2 := abel_3d_eC_dyadic hH₁ hH hK₁ hK hK2 hL₁ hL hL2 (-θ)
    (fun h k l => F (-(h : ℤ)) k l) hB hneg
  rw [abs_neg] at hb2
  have heq_neg :
      ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F (-(h : ℤ)) k l * BettinChandee.eC (θ * ((-(h : ℤ) : ℤ) : ℝ) / ((k : ℝ) * (l : ℝ))) =
        ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F (-(h : ℤ)) k l * BettinChandee.eC ((-θ) * (h : ℝ) / ((k : ℝ) * (l : ℝ))) := by
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    congr 2; push_cast; ring
  have heq_pos :
      ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F (h : ℤ) k l * BettinChandee.eC (θ * (((h : ℤ) : ℝ)) / ((k : ℝ) * (l : ℝ))) =
        ∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
          F (h : ℤ) k l * BettinChandee.eC (θ * (h : ℝ) / ((k : ℝ) * (l : ℝ))) := by
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    congr 2
  rw [heq_pos, heq_neg]
  have htri := norm_add_le
    (∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
      F (h : ℤ) k l * BettinChandee.eC (θ * (h : ℝ) / ((k : ℝ) * (l : ℝ))))
    (∑ h ∈ Finset.Icc H₁ H₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ l ∈ Finset.Icc L₁ L₂,
      F (-(h : ℤ)) k l * BettinChandee.eC ((-θ) * (h : ℝ) / ((k : ℝ) * (l : ℝ))))
  linarith only [htri, hb1, hb2]

end FouvryRadziwill
