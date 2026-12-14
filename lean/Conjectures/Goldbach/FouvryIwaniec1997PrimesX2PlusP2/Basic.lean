import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Core Definitions and Prime Reduction -/

/-- Admissible pairs `(l, m)` with `l ≥ 1` odd, `m ≥ 2` even, `gcd l m = 1`, `l^2 + m^2 ≤ X`. -/
def admissiblePairs (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (X + 1)) ×ˢ (Finset.range (X + 1))).filter (fun p =>
    1 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧
    Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ X)

/-- Unconstrained odd-even pairs `(l, m)` without the coprimality condition. -/
def oddEvenPairs (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (X + 1)) ×ˢ (Finset.range (X + 1))).filter (fun p =>
    1 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ X)

/-- Gaussian integers `w = a + i b` with `gnorm w ≤ X` and `2 ∣ w - 1` (`a` odd, `b` even). -/
def oddEvenBall (X : ℕ) : Finset GaussianInt :=
  (gBall X).filter (fun w => (2 : GaussianInt) ∣ w - 1)

/-- Weight `Λ(l)` on pairs `(l, m)`. -/
def pairWeight (p : ℕ × ℕ) : ℝ := vonMangoldt p.1

/-- Total weighted mass `A(X)`. -/
def totalMass (X : ℕ) : ℝ :=
  ∑ p ∈ admissiblePairs X, pairWeight p

/-- Weighted prime sum `∑_{(l,m) ∈ I(X), l^2+m^2 prime} Λ(l)`. -/
def primeSum (X : ℕ) : ℝ :=
  ∑ p ∈ (admissiblePairs X).filter (fun p => Nat.Prime (p.1 ^ 2 + p.2 ^ 2)), pairWeight p

/-- Sifted weighted sum `S(A, z)`. -/
def siftedSum (X z : ℕ) : ℝ :=
  ∑ p ∈ (admissiblePairs X).filter (fun p =>
    ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ (p.1 ^ 2 + p.2 ^ 2)), pairWeight p

/-- Sifted weighted sum restricted to multiples of `d`: `S(A_d, z)`. -/
def siftedSumDiv (X d z : ℕ) : ℝ :=
  ∑ p ∈ (admissiblePairs X).filter (fun p =>
    d ∣ (p.1 ^ 2 + p.2 ^ 2) ∧
    ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ (p.1 ^ 2 + p.2 ^ 2)), pairWeight p

/-- Target prime-counting set matching the frozen statement. -/
def targetPrimes (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p =>
    Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ l ^ 2 + m ^ 2 = p)

lemma mem_admissiblePairs {X : ℕ} {p : ℕ × ℕ} :
    p ∈ admissiblePairs X ↔
      1 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧
      Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ X := by
  simp only [admissiblePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 : p.1 < X + 1 := by nlinarith [h.1, h.2.2.2.2.2]
    have h2 : p.2 < X + 1 := by nlinarith [h.2.1, h.2.2.2.2.2]
    exact ⟨⟨h1, h2⟩, h⟩

lemma mem_oddEvenPairs {X : ℕ} {p : ℕ × ℕ} :
    p ∈ oddEvenPairs X ↔
      1 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ X := by
  simp only [oddEvenPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 : p.1 < X + 1 := by nlinarith [h.1, h.2.2.2.2]
    have h2 : p.2 < X + 1 := by nlinarith [h.2.1, h.2.2.2.2]
    exact ⟨⟨h1, h2⟩, h⟩

lemma two_dvd_sub_one_iff (w : GaussianInt) :
    (2 : GaussianInt) ∣ w - 1 ↔ w.re % 2 = 1 ∧ w.im % 2 = 0 := by
  rcases w with ⟨a, b⟩
  constructor
  · rintro ⟨⟨u, v⟩, hq⟩
    have hre : a - 1 = 2 * u := by
      have := congrArg Zsqrtd.re hq
      simpa using this
    have him : b = 2 * v := by
      have := congrArg Zsqrtd.im hq
      simpa using this
    dsimp only
    omega
  · rintro ⟨hre, him⟩
    dsimp only at hre him
    refine ⟨⟨(a - 1) / 2, b / 2⟩, ?_⟩
    ext <;> simp <;> omega

lemma pairWeight_nonneg (p : ℕ × ℕ) : 0 ≤ pairWeight p :=
  vonMangoldt_nonneg

lemma admissible_norm_ge_five {X : ℕ} {p : ℕ × ℕ} (hp : p ∈ admissiblePairs X) :
    5 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rcases mem_admissiblePairs.1 hp with ⟨h1, h2, _, _, _, _⟩
  nlinarith

lemma admissible_norm_mod_four {X : ℕ} {p : ℕ × ℕ} (hp : p ∈ admissiblePairs X) :
    (p.1 ^ 2 + p.2 ^ 2) % 4 = 1 := by
  rcases mem_admissiblePairs.1 hp with ⟨_, _, h1, h2, _, _⟩
  obtain ⟨k, hk⟩ : ∃ k, p.1 = 2 * k + 1 := ⟨p.1 / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, p.2 = 2 * j := ⟨p.2 / 2, by omega⟩
  rw [hk, hj]
  ring_nf
  omega

/-- Every prime divisor of `l^2 + m^2` for coprime odd `l` and even `m` satisfies `q % 4 = 1`. -/
lemma prime_dvd_admissible_mod_four {l m q : ℕ} (hl : l % 2 = 1) (hm : m % 2 = 0)
    (hcop : Nat.Coprime l m) (hq : Nat.Prime q) (hdvd : q ∣ l ^ 2 + m ^ 2) :
    q % 4 = 1 := by
  have hodd : q ≠ 2 := by
    rintro rfl
    have : (l ^ 2 + m ^ 2) % 2 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k + 1 := ⟨l / 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      ring_nf; omega
    omega
  have hq3 : q % 4 ≠ 3 := by
    intro h3
    haveI : Fact (Nat.Prime q) := ⟨hq⟩
    have hnot : ¬ IsSquare (-1 : ZMod q) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      exact not_not.mpr h3
    have hq_not_m : ¬ q ∣ m := by
      intro hqm
      have hql2 : q ∣ l ^ 2 := (Nat.dvd_add_left (dvd_pow hqm two_ne_zero)).1 hdvd
      have hql : q ∣ l := hq.dvd_of_dvd_pow hql2
      have := Nat.dvd_gcd hql hqm
      rw [hcop.gcd_eq_one] at this
      exact hq.not_dvd_one this
    have hm0 : (m : ZMod q) ≠ 0 := by
      intro h0
      exact hq_not_m ((ZMod.natCast_eq_zero_iff m q).1 h0)
    have hsum0 : (l : ZMod q) ^ 2 + (m : ZMod q) ^ 2 = 0 := by
      have : ((l ^ 2 + m ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
      simpa using this
    apply hnot
    refine ⟨(l : ZMod q) * (m : ZMod q)⁻¹, ?_⟩
    have hmul : ((l : ZMod q) * (m : ZMod q)⁻¹) * ((l : ZMod q) * (m : ZMod q)⁻¹) =
        (l : ZMod q) ^ 2 * ((m : ZMod q) ^ 2)⁻¹ := by
      ring
    rw [hmul]
    have hl2 : (l : ZMod q) ^ 2 = -((m : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
    rw [hl2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hm0)]
  have hq2 := hq.eq_two_or_odd
  rcases hq2 with rfl | hqodd
  · exact absurd rfl hodd
  · omega

/-- Uniqueness of representation of a prime `p = l^2 + m^2` with `l` odd and `m` even. -/
lemma prime_sq_add_sq_unique {p l1 m1 l2 m2 : ℕ} (hp : Nat.Prime p)
    (h1 : l1 ^ 2 + m1 ^ 2 = p) (h2 : l2 ^ 2 + m2 ^ 2 = p)
    (hl1 : l1 % 2 = 1) (hm1 : m1 % 2 = 0) (hl2 : l2 % 2 = 1) (hm2 : m2 % 2 = 0) :
    l1 = l2 ∧ m1 = m2 := by
  have hm1_pos : 0 < m1 := by
    by_contra h0
    have hm10 : m1 = 0 := by omega
    rw [hm10, zero_pow two_ne_zero, add_zero] at h1
    have h1' : l1 * l1 = p := by simpa [sq] using h1
    rcases hp.eq_one_or_self_of_dvd l1 ⟨l1, h1'.symm⟩ with h | h <;> nlinarith [hp.two_le]
  have hm2_pos : 0 < m2 := by
    by_contra h0
    have hm20 : m2 = 0 := by omega
    rw [hm20, zero_pow two_ne_zero, add_zero] at h2
    have h2' : l2 * l2 = p := by simpa [sq] using h2
    rcases hp.eq_one_or_self_of_dvd l2 ⟨l2, h2'.symm⟩ with h | h <;> nlinarith [hp.two_le]
  have hprod : ((l1 : ℤ) * m2 - (l2 : ℤ) * m1) * ((l1 : ℤ) * m2 + (l2 : ℤ) * m1) =
      ((p : ℤ)) * ((m2 : ℤ) ^ 2 - (m1 : ℤ) ^ 2) := by
    have h1z : (l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
    have h2z : (l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
    nlinarith
  have hdvd_prod : (p : ℤ) ∣ ((l1 : ℤ) * m2 - (l2 : ℤ) * m1) * ((l1 : ℤ) * m2 + (l2 : ℤ) * m1) :=
    ⟨(m2 : ℤ) ^ 2 - (m1 : ℤ) ^ 2, hprod⟩
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd hdvd_prod with hsub | hadd
  · have hlt : |(l1 : ℤ) * m2 - (l2 : ℤ) * m1| < (p : ℤ) := by
      have h1z : (l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h2z : (l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
      have hl1p : (0 : ℤ) < l1 := by omega
      have hl2p : (0 : ℤ) < l2 := by omega
      have hm1p : (0 : ℤ) < m1 := by exact_mod_cast hm1_pos
      have hm2p : (0 : ℤ) < m2 := by exact_mod_cast hm2_pos
      have hpos1 : (0 : ℤ) < (l1 : ℤ) * m2 := mul_pos hl1p hm2p
      have hpos2 : (0 : ℤ) < (l2 : ℤ) * m1 := mul_pos hl2p hm1p
      have hpz_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hb1 : (l1 : ℤ) * m2 < (p : ℤ) := by
        have hsq : ((l1 : ℤ) * m2) ^ 2 < (p : ℤ) ^ 2 := by
          have hexp : ((l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2) * ((l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2) -
              ((l1 : ℤ) * m2) ^ 2 =
              ((l1 : ℤ) * l2) ^ 2 + ((m1 : ℤ) * l2) ^ 2 + ((m1 : ℤ) * m2) ^ 2 := by ring
          have hll : (0 : ℤ) < ((l1 : ℤ) * l2) ^ 2 := sq_pos_of_pos (mul_pos hl1p hl2p)
          have hml : (0 : ℤ) ≤ ((m1 : ℤ) * l2) ^ 2 := sq_nonneg _
          have hmm : (0 : ℤ) ≤ ((m1 : ℤ) * m2) ^ 2 := sq_nonneg _
          rw [h1z, h2z] at hexp
          linarith only [hexp, hll, hml, hmm]
        nlinarith only [hsq, hpos1, hpz_pos]
      have hb2 : (l2 : ℤ) * m1 < (p : ℤ) := by
        have hsq : ((l2 : ℤ) * m1) ^ 2 < (p : ℤ) ^ 2 := by
          have hexp : ((l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2) * ((l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2) -
              ((l2 : ℤ) * m1) ^ 2 =
              ((l1 : ℤ) * l2) ^ 2 + ((l1 : ℤ) * m2) ^ 2 + ((m1 : ℤ) * m2) ^ 2 := by ring
          have hll : (0 : ℤ) < ((l1 : ℤ) * l2) ^ 2 := sq_pos_of_pos (mul_pos hl1p hl2p)
          have hlm : (0 : ℤ) ≤ ((l1 : ℤ) * m2) ^ 2 := sq_nonneg _
          have hmm : (0 : ℤ) ≤ ((m1 : ℤ) * m2) ^ 2 := sq_nonneg _
          rw [h1z, h2z] at hexp
          linarith only [hexp, hll, hlm, hmm]
        nlinarith only [hsq, hpos2, hpz_pos]
      rw [abs_lt]
      constructor <;> linarith only [hpos1, hpos2, hb1, hb2]
    have hzero : (l1 : ℤ) * m2 - (l2 : ℤ) * m1 = 0 := by
      rcases hsub with ⟨k, hk⟩
      have hpz_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      rw [hk, abs_mul, abs_of_pos hpz_pos] at hlt
      have hk_nn : 0 ≤ |k| := abs_nonneg k
      have hk0 : |k| = 0 := by nlinarith only [hlt, hk_nn, hpz_pos]
      rw [abs_eq_zero.1 hk0, mul_zero] at hk
      exact hk
    have hmul_eq : l1 * m2 = l2 * m1 := by exact_mod_cast sub_eq_zero.1 hzero
    have hsq_eq : l1 ^ 2 * p = l2 ^ 2 * p := by
      calc l1 ^ 2 * p = l1 ^ 2 * (l2 ^ 2 + m2 ^ 2) := by rw [h2]
        _ = l1 ^ 2 * l2 ^ 2 + (l1 * m2) ^ 2 := by ring
        _ = l1 ^ 2 * l2 ^ 2 + (l2 * m1) ^ 2 := by rw [hmul_eq]
        _ = l2 ^ 2 * (l1 ^ 2 + m1 ^ 2) := by ring
        _ = l2 ^ 2 * p := by rw [h1]
    have hl_eq : l1 = l2 := by
      have : l1 ^ 2 = l2 ^ 2 := Nat.eq_of_mul_eq_mul_right hp.pos hsq_eq
      nlinarith only [this]
    have hm_eq : m1 = m2 := by
      rw [hl_eq] at h1
      have : m1 ^ 2 = m2 ^ 2 := by linarith only [h1, h2]
      nlinarith only [this]
    exact ⟨hl_eq, hm_eq⟩
  · have hpos : (0 : ℤ) < (l1 : ℤ) * m2 + (l2 : ℤ) * m1 := by
      have : 0 < l1 := by omega
      have : 0 < l2 := by omega
      positivity
    have hle : (l1 : ℤ) * m2 + (l2 : ℤ) * m1 ≤ (p : ℤ) := by
      have h1z : (l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h2z : (l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
      have hcs : ((l1 : ℤ) * m2 + (l2 : ℤ) * m1) ^ 2 ≤
          ((l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2) * ((l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2) := by
        have hid : ((l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2) * ((l2 : ℤ) ^ 2 + (m2 : ℤ) ^ 2) -
            ((l1 : ℤ) * m2 + (l2 : ℤ) * m1) ^ 2 = ((l1 : ℤ) * l2 - (m1 : ℤ) * m2) ^ 2 := by ring
        have hnn : 0 ≤ ((l1 : ℤ) * l2 - (m1 : ℤ) * m2) ^ 2 := sq_nonneg _
        linarith only [hid, hnn]
      rw [h1z, h2z] at hcs
      have hpz_nn : (0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.pos.le
      nlinarith only [hcs, hpos, hpz_nn]
    have heq : (l1 : ℤ) * m2 + (l2 : ℤ) * m1 = (p : ℤ) := by
      rcases hadd with ⟨k, hk⟩
      have hpz_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hk1 : 1 ≤ k := by nlinarith only [hpos, hk, hpz_pos]
      have hk_le1 : k ≤ 1 := by nlinarith only [hle, hk, hpz_pos]
      have hk_eq : k = 1 := by omega
      rw [hk, hk_eq, mul_one]
    have hpar : ((l1 : ℤ) * m2 + (l2 : ℤ) * m1) % 2 = 0 := by
      have hm1z : (m1 : ℤ) % 2 = 0 := by exact_mod_cast hm1
      have hm2z : (m2 : ℤ) % 2 = 0 := by exact_mod_cast hm2
      obtain ⟨j1, hj1⟩ : ∃ j1 : ℤ, (m1 : ℤ) = 2 * j1 := ⟨(m1 : ℤ) / 2, by omega⟩
      obtain ⟨j2, hj2⟩ : ∃ j2 : ℤ, (m2 : ℤ) = 2 * j2 := ⟨(m2 : ℤ) / 2, by omega⟩
      have heven : (l1 : ℤ) * m2 + (l2 : ℤ) * m1 = 2 * ((l1 : ℤ) * j2 + (l2 : ℤ) * j1) := by
        rw [hj1, hj2]; ring
      rw [heven]; exact Int.mul_emod_right 2 _
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have h1z : (l1 : ℤ) ^ 2 + (m1 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have hl1z : (l1 : ℤ) % 2 = 1 := by exact_mod_cast hl1
      have hm1z : (m1 : ℤ) % 2 = 0 := by exact_mod_cast hm1
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (l1 : ℤ) = 2 * k + 1 := ⟨(l1 : ℤ) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (m1 : ℤ) = 2 * j := ⟨(m1 : ℤ) / 2, by omega⟩
      have hodd : (p : ℤ) = 2 * (2 * k ^ 2 + 2 * k + 2 * j ^ 2) + 1 := by
        rw [← h1z, hk, hj]; ring
      rw [hodd, Int.add_emod, Int.mul_emod_right]; norm_num
    rw [heq] at hpar
    omega

/-- Sifting up to `sqrt X + 1` leaves only prime values of `l^2 + m^2`. -/
lemma siftedSum_le_primeSum (X : ℕ) :
    siftedSum X (Nat.sqrt X + 1) ≤ primeSum X := by
  unfold siftedSum primeSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => pairWeight_nonneg p)
  intro p hp
  rcases Finset.mem_filter.1 hp with ⟨hmem, hno⟩
  refine Finset.mem_filter.2 ⟨hmem, ?_⟩
  have hge5 : 5 ≤ p.1 ^ 2 + p.2 ^ 2 := admissible_norm_ge_five hmem
  have hleX : p.1 ^ 2 + p.2 ^ 2 ≤ X := (mem_admissiblePairs.1 hmem).2.2.2.2.2
  by_contra hnotp
  set q := (p.1 ^ 2 + p.2 ^ 2).minFac
  have hqp : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p.1 ^ 2 + p.2 ^ 2 := Nat.minFac_dvd _
  have hqsq : q ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    have := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq, q] using this
  have hqle : q ≤ Nat.sqrt X := (Nat.le_sqrt).2 (by simpa [sq] using hqsq.trans hleX)
  exact hno q hqp (by omega) hqdvd

/-- Proper prime powers `l = q^k` (`k ≥ 2`) up to `L` have von Mangoldt sum bounded by `2 * √L * (log L)^2`. -/
lemma sum_vonMangoldt_not_prime_le (L : ℕ) (hL : 2 ≤ L) :
    ∑ l ∈ (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l), vonMangoldt l ≤
      4 * Real.sqrt (L : ℝ) * (Real.log (L : ℝ)) ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  let S := (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l ∧ IsPrimePow l)
  have hsub : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l), vonMangoldt l =
      ∑ l ∈ S, vonMangoldt l := by
    refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hnot => ?_)).symm
    · simp only [S, Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.1⟩
    · simp only [S, Finset.mem_filter] at hl hnot
      have hnp : ¬ IsPrimePow l := fun hp => hnot ⟨hl.1, hl.2, hp⟩
      exact vonMangoldt_eq_zero_iff.2 hnp
  rw [hsub]
  have hle_each : ∀ l ∈ S, vonMangoldt l ≤ Real.log (L : ℝ) := by
    intro l hl
    have hlL : l ≤ L := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
    have h1 := vonMangoldt_le_log (n := l)
    have hlpos : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1
    exact h1.trans (Real.log_le_log (by linarith) (by exact_mod_cast hlL))
  have hsum_card : ∑ l ∈ S, vonMangoldt l ≤ (S.card : ℝ) * Real.log (L : ℝ) := by
    calc ∑ l ∈ S, vonMangoldt l ≤ ∑ _l ∈ S, Real.log (L : ℝ) := Finset.sum_le_sum hle_each
      _ = (S.card : ℝ) * Real.log (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  let P := (Finset.Icc 2 (Nat.sqrt L)) ×ˢ (Finset.Icc 2 (Nat.log 2 L + 1))
  have hS_sub : S ⊆ P.image (fun pk => pk.1 ^ pk.2) := by
    intro l hl
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hl
    rcases (isPrimePow_nat_iff l).1 hl.2.2 with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hk1
      have : k = 1 := by omega
      subst this
      simp at hl
      exact hl.2.1 hp
    have hp2 : 2 ≤ p := hp.two_le
    have hpsq : p ^ 2 ≤ L := (Nat.pow_le_pow_right hp.pos hk2).trans hl.1.2
    have hple : p ≤ Nat.sqrt L := Nat.le_sqrt.2 (by simpa [sq] using hpsq)
    have hkle : k ≤ Nat.log 2 L + 1 := by
      have h2k : 2 ^ k ≤ L := (Nat.pow_le_pow_left hp2 k).trans hl.1.2
      have := Nat.le_log_of_pow_le (by norm_num) h2k
      omega
    exact Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hp2, hple⟩, Finset.mem_Icc.2 ⟨hk2, hkle⟩⟩, rfl⟩
  have hcard_le : (S.card : ℝ) ≤ 4 * Real.sqrt (L : ℝ) * Real.log (L : ℝ) := by
    have hc1 : S.card ≤ P.card := (Finset.card_le_card hS_sub).trans Finset.card_image_le
    have hcP : P.card = (Finset.Icc 2 (Nat.sqrt L)).card * (Finset.Icc 2 (Nat.log 2 L + 1)).card :=
      Finset.card_product _ _
    have hcA : (Finset.Icc 2 (Nat.sqrt L)).card ≤ Nat.sqrt L := by simp
    have hcB : (Finset.Icc 2 (Nat.log 2 L + 1)).card ≤ Nat.log 2 L := by simp
    have hsqrt_le : (Nat.sqrt L : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by positivity) hLpos.le]
      rw [sq]
      exact_mod_cast Nat.sqrt_le L
    have hlog2_le : (Nat.log 2 L : ℝ) ≤ 2 * Real.log (L : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 L) ≤ (L : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_pow : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      nlinarith
    have hc_prod : (S.card : ℝ) ≤ (Nat.sqrt L : ℝ) * (Nat.log 2 L : ℝ) := by
      have : S.card ≤ Nat.sqrt L * Nat.log 2 L := hc1.trans (hcP ▸ Nat.mul_le_mul hcA hcB)
      exact_mod_cast this
    calc (S.card : ℝ) ≤ (Nat.sqrt L : ℝ) * (Nat.log 2 L : ℝ) := hc_prod
      _ ≤ Real.sqrt (L : ℝ) * (2 * Real.log (L : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (by positivity) (Real.sqrt_nonneg _)
      _ ≤ 4 * Real.sqrt (L : ℝ) * Real.log (L : ℝ) := by nlinarith [Real.sqrt_nonneg (L : ℝ)]
  calc ∑ l ∈ S, vonMangoldt l ≤ (S.card : ℝ) * Real.log (L : ℝ) := hsum_card
    _ ≤ (4 * Real.sqrt (L : ℝ) * Real.log (L : ℝ)) * Real.log (L : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlog_pos.le
    _ = 4 * Real.sqrt (L : ℝ) * (Real.log (L : ℝ)) ^ 2 := by ring

/-- Reduction of the frozen prime-counting lower bound to a lower bound on `primeSum X`. -/
lemma targetPrimes_lower_of_primeSum
    (hmain : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₁ : ℕ, 4 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      c₁ * (X : ℝ) / Real.log (X : ℝ) ≤ primeSum X) :
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      ((targetPrimes X).card : ℝ) ≥ c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨c₁, hc₁, X₁, hX₁, hbound⟩ := hmain
  have hev : ∀ᶠ x : ℝ in atTop,
      4 * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 ≤ (c₁ / 2) * x / Real.log x := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (4 * u) ^ 3 * Real.exp (-u)) atTop (nhds 0) := by
        have : (fun u : ℝ => (4 * u) ^ 3 * Real.exp (-u)) = fun u => 64 * (u ^ 3 * Real.exp (-u)) := by
          ext u; ring
        rw [this]
        simpa using hpow.const_mul 64
      have hcomp := h1.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      rw [Function.comp_apply, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
        Real.rpow_def_of_pos hxpos, div_eq_mul_inv, Real.exp_neg, one_div]
      ring
    have hpos : (0 : ℝ) < c₁ / 8 := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hpos), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx1
    have hx14 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hmul : (Real.log x) ^ 3 < (c₁ / 8) * x ^ (1 / 4 : ℝ) := (div_lt_iff₀ hx14).1 hx
    rw [le_div_iff₀ hlogpos]
    have h34 : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hxpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₂, hX₂⟩ := hev
  let X₀ : ℕ := max X₁ (max 16 ⌈X₂⌉₊)
  refine ⟨c₁, hc₁, X₀, by omega, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hP := hbound X (le_trans (le_max_left _ _) hX)
  let S := (admissiblePairs X).filter (fun p => Nat.Prime (p.1 ^ 2 + p.2 ^ 2))
  let Sp := S.filter (fun p => Nat.Prime p.1)
  let Snp := S.filter (fun p => ¬ Nat.Prime p.1)
  have hsplit : primeSum X = (∑ p ∈ Sp, pairWeight p) + (∑ p ∈ Snp, pairWeight p) := by
    unfold primeSum
    exact (Finset.sum_filter_add_sum_filter_not S (fun p => Nat.Prime p.1) pairWeight).symm
  have hSp_le : ∑ p ∈ Sp, pairWeight p ≤ ((targetPrimes X).card : ℝ) * (Real.log (X : ℝ) / 2) := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2) (Sp : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Sp, S, Finset.mem_filter, mem_admissiblePairs] at hp1 hp2
      have huniq := prime_sq_add_sq_unique hp1.1.2 rfl heq.symm
        hp1.1.1.2.2.1 hp1.1.1.2.2.2.1 hp2.1.1.2.2.1 hp2.1.1.2.2.2.1
      exact Prod.ext huniq.1 huniq.2
    have himg : Sp.image (fun p => p.1 ^ 2 + p.2 ^ 2) ⊆ targetPrimes X := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
      simp only [Sp, S, Finset.mem_filter, mem_admissiblePairs] at hp
      simp only [targetPrimes, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.2.two_le, hp.1.1.2.2.2.2.2⟩, hp.1.2, p.1, p.2, hp.2, rfl⟩
    have hcard_le : Sp.card ≤ (targetPrimes X).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have heach : ∀ p ∈ Sp, pairWeight p ≤ Real.log (X : ℝ) / 2 := by
      intro p hp
      simp only [Sp, S, Finset.mem_filter, mem_admissiblePairs] at hp
      have hlsq : (p.1 : ℝ) ^ 2 ≤ (X : ℝ) := by
        have : p.1 ^ 2 ≤ X := le_trans (Nat.le_add_right _ _) hp.1.1.2.2.2.2.2
        exact_mod_cast this
      have hlpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.2.pos
      have hlog2 : 2 * Real.log (p.1 : ℝ) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (p.1 : ℝ) ^ 2) hlsq
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      unfold pairWeight
      have := vonMangoldt_le_log (n := p.1)
      linarith
    calc ∑ p ∈ Sp, pairWeight p ≤ ∑ _p ∈ Sp, (Real.log (X : ℝ) / 2) := Finset.sum_le_sum heach
      _ = (Sp.card : ℝ) * (Real.log (X : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((targetPrimes X).card : ℝ) * (Real.log (X : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hSnp_le : ∑ p ∈ Snp, pairWeight p ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    let L := Nat.sqrt X
    have hL2 : 2 ≤ L := by
      have : 16 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
      exact Nat.le_sqrt.2 (by omega)
    have hsub : Snp ⊆ ((Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l)) ×ˢ (Finset.Icc 1 L) := by
      intro p hp
      simp only [Snp, S, Finset.mem_filter, mem_admissiblePairs] at hp
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.1.1.1, ?_⟩, hp.2⟩,
        Finset.mem_Icc.2 ⟨by omega, ?_⟩⟩
      · exact Nat.le_sqrt.2 (by nlinarith [hp.1.1.2.2.2.2.2])
      · exact Nat.le_sqrt.2 (by nlinarith [hp.1.1.2.2.2.2.2])
    have hsum1 : ∑ p ∈ Snp, pairWeight p ≤
        ∑ p ∈ ((Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l)) ×ˢ (Finset.Icc 1 L), pairWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pairWeight_nonneg _)
    rw [Finset.sum_product] at hsum1
    have hsum2 : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l),
        ∑ _m ∈ Finset.Icc 1 L, vonMangoldt l =
        (L : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l), vonMangoldt l := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hL_le_sqrt : (L : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
    have hL_le_X : (L : ℝ) ≤ (X : ℝ) := by
      have : L ≤ X := Nat.sqrt_le_self X
      exact_mod_cast this
    have hsqrtL : Real.sqrt (L : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.sqrt (L : ℝ) ≤ Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_le_sqrt hL_le_sqrt
      have h2 : Real.sqrt (Real.sqrt (X : ℝ)) = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
      linarith
    have hlogL : Real.log (L : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hL_le_X
    have hLpos : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have h34 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; norm_num
    have hvm := sum_vonMangoldt_not_prime_le L hL2
    calc ∑ p ∈ Snp, pairWeight p
        ≤ (L : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => ¬ Nat.Prime l), vonMangoldt l := by
          simpa [pairWeight] using hsum1.trans_eq hsum2
      _ ≤ (L : ℝ) * (4 * Real.sqrt (L : ℝ) * (Real.log (L : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hvm (by positivity)
      _ ≤ Real.sqrt (X : ℝ) * (4 * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          refine mul_le_mul hL_le_sqrt ?_ (by positivity) (Real.sqrt_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrtL (by norm_num))
            (pow_le_pow_left₀ hLpos hlogL 2) (by positivity) (by positivity)
      _ = 4 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [← h34]; ring
  have hXge2 : X₂ ≤ (X : ℝ) := by
    have h1 : ⌈X₂⌉₊ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    exact (Nat.le_ceil X₂).trans (by exact_mod_cast h1)
  have htail_small := hX₂ (X : ℝ) hXge2
  have hhalf : (c₁ / 2) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((targetPrimes X).card : ℝ) * (Real.log (X : ℝ) / 2) := by
    have hsub1 : c₁ * (X : ℝ) / Real.log (X : ℝ) - (c₁ / 2) * (X : ℝ) / Real.log (X : ℝ) =
        (c₁ / 2) * (X : ℝ) / Real.log (X : ℝ) := by ring
    linarith [hP, hsplit, hSp_le, hSnp_le, htail_small, hsub1]
  rw [ge_iff_le, div_le_iff₀ (sq_pos_of_pos hlogX_pos)]
  have hmul := mul_le_mul_of_nonneg_right hhalf hlogX_pos.le
  rw [div_mul_cancel₀ _ hlogX_pos.ne'] at hmul
  linarith

/-! ### Part 2: Twisted GRH Bound and Progression Bound from `Main` + `GrhProgressionError` -/

/-- Uniform GRH bound for twisted von Mangoldt sums `∑_{k ≤ X} χ(k) Λ(k)`. -/
theorem grh_twistedVonMangoldt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
        GoldbachProgression.principalMainTerm χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨D, hD, hEst⟩ := Goldbach.uniform_smoothed_dirichlet_estimate LFunction_eq_zero_re
  refine ⟨D + 2, by linarith, fun q _ χ X hX => ?_⟩
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * GoldbachSmoothing.kernel (X : ℝ) h 1
  let S : ℂ := GoldbachProgression.twistedVonMangoldt χ X
  let P : ℂ := GoldbachProgression.principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := GoldbachSmoothing.norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
          ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEst q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, GoldbachProgression.principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : GoldbachSmoothing.kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [GoldbachSmoothing.kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * GoldbachSmoothing.kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hHalf]
    calc ‖Goldbach.principalFlag χ‖ * (h / 2) ≤ 1 * (h / 2) :=
          mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) := add_le_add hXS (add_le_add hAM hMP)
    _ = (D + 2) * h * L ^ 2 := by ring

/-- Uniform GRH bound for von Mangoldt sums in arithmetic progressions. -/
theorem grh_progression_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

/-- Local bias factor at an odd prime `p`: `(1 + 1/(p^2-1))` for `p ≡ 3 (4)` and `(1 - 1/(p-1)^2)` for `p ≡ 1 (4)`. -/
def localBias (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ p % 4 = 3 then 1 + 1 / ((p : ℝ) ^ 2 - 1)
  else if Nat.Prime p ∧ p % 4 = 1 then 1 - 1 / (((p : ℝ) - 1) ^ 2)
  else 1

/-- Partial local bias product up to `z`: `∏_{3 ≤ p < z} localBias p`. -/
def partialBias (z : ℕ) : ℝ :=
  ∏ p ∈ Finset.Ico 3 z, localBias p

/-- Sifting product for `A`: `V_A(z) = ∏_{5 ≤ p < z, p prime, p ≡ 1 (4)} (1 - 2/p)`. -/
def sieveProdA (z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico 5 z).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1 - 2 / (p : ℝ))

/-- Sifting product for `B`: `V_B(z) = ∏_{3 ≤ p < z, p ≡ 1(4)} ((p-1)/p)^2 * ∏_{p ≡ 3(4)} (1 - 1/p^2)`. -/
def sieveProdB (z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico 3 z).filter Nat.Prime,
    if p % 4 = 1 then ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 else 1 - 1 / (p : ℝ) ^ 2

/-- Exact algebraic identity: `partialBias z * sieveProdB z = sieveProdA z` for every `z ≥ 3`. -/
lemma partialBias_mul_sieveProdB (z : ℕ) :
    partialBias z * sieveProdB z = sieveProdA z := by
  unfold partialBias sieveProdB sieveProdA
  have hfilt : ∏ p ∈ Finset.Ico 3 z, localBias p =
      ∏ p ∈ (Finset.Ico 3 z).filter Nat.Prime, localBias p := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have hnp : ¬ Nat.Prime p := fun hp => hnot (Finset.mem_filter.2 ⟨‹_›, hp⟩)
    simp [localBias, hnp]
  rw [hfilt, ← Finset.prod_mul_distrib]
  have hsub : (Finset.Ico 5 z).filter (fun p => Nat.Prime p ∧ p % 4 = 1) ⊆
      (Finset.Ico 3 z).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
  symm
  refine Finset.prod_subset_one_on_sdiff hsub ?_ ?_
  · intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico] at hp
    have hprime : Nat.Prime p := hp.1.2
    have hp3 : 3 ≤ p := hp.1.1.1
    have hp_odd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    have hmod3 : p % 4 = 3 := by
      by_contra hne
      have hmod1 : p % 4 = 1 := by omega
      have hp5 : 5 ≤ p := by omega
      exact hp.2 ⟨⟨hp5, hp.1.1.2⟩, hprime, hmod1⟩
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      nlinarith
    have hnot1 : ¬ p % 4 = 1 := by omega
    unfold localBias
    rw [if_pos ⟨hprime, hmod3⟩, if_neg hnot1]
    field_simp [hp_ne, hp2_ne]
    ring
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    have hprime : Nat.Prime p := hp.2.1
    have hmod1 : p % 4 = 1 := hp.2.2
    have hp5 : 5 ≤ p := hp.1.1
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    have hnot3 : ¬ p % 4 = 3 := by omega
    unfold localBias
    rw [if_neg (fun h => hnot3 h.2), if_pos ⟨hprime, hmod1⟩, if_pos hmod1]
    field_simp [hp_ne, hpm1_ne]
    ring

end

end FouvryIwaniec1997
