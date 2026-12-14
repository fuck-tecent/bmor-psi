import Mathlib
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.Entropy
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.LogMeasure

/-!
# Base Measure and Liouville Lemmas for Tao-Teravainen (2018)

Self-contained foundation (pure Mathlib plus Tao2016 Entropy and LogMeasure, no Main):
- Liouville three-point definitions (`liouville3`, `fLog3`), primorials (`primorialW`), and dyadic prime bands,
- Truncated logarithmic measure on `(A, N]` with sharp shift invariance, mod-M uniformity, and truncation error.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-! ### Section 1: Liouville three-point definitions, primorials, and dyadic bands -/

/-- The Liouville function `(-1)^Ω(n)` on natural numbers. -/
def lam (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Nat.primeFactorsList n).length

/-- Boolean parity of `Ω(n)`. -/
def lamBool (n : ℕ) : Bool :=
  decide ((Nat.primeFactorsList n).length % 2 = 0)

/-- Real sign `±1` associated with a boolean. -/
def boolSign (b : Bool) : ℝ :=
  if b then (1 : ℝ) else (-1 : ℝ)

/-- Three-point Liouville product with step `a`. -/
def liouville3 (a n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (Nat.primeFactorsList n).length) *
    ((-1 : ℝ) ^ (Nat.primeFactorsList (n + a)).length) *
    ((-1 : ℝ) ^ (Nat.primeFactorsList (n + 2 * a)).length)

/-- Logarithmically averaged three-point Liouville correlation up to `⌊x⌋₊`. -/
def fLog3 (x : ℝ) (a : ℕ) : ℝ :=
  (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liouville3 a n / (n : ℝ)

/-- Primorial `∏_{1 ≤ p ≤ w, p prime} p`, definitionally equal to `GrhRoughModelPrimes.primorialW w`. -/
def primorialW (w : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 w).filter Nat.Prime, p

/-- Primes in the dyadic interval `(2^m, 2^(m+1)]`. -/
def dyadicPrimes (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime

/-- Primes up to `M`. -/
def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Nat.Prime

lemma boolSign_lamBool (n : ℕ) : boolSign (lamBool n) = lam n := by
  unfold boolSign lamBool lam
  by_cases h : (Nat.primeFactorsList n).length % 2 = 0
  · simp only [h, decide_true, ↓reduceIte]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

lemma abs_lam (n : ℕ) : |lam n| = 1 := by
  rw [← boolSign_lamBool, abs_boolSign]

lemma lam_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : lam (a * b) = lam a * lam b := by
  unfold lam
  have hlen : (Nat.primeFactorsList (a * b)).length =
      (Nat.primeFactorsList a).length + (Nat.primeFactorsList b).length := by
    rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]
  rw [hlen, pow_add]

lemma lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  simp [lam, Nat.primeFactorsList_prime hp]

lemma lam_prime_mul {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : lam (p * n) = -lam n := by
  rw [lam_mul hp.ne_zero hn, lam_prime hp]
  ring

lemma abs_liouville3 (a n : ℕ) : |liouville3 a n| = 1 := by
  unfold liouville3
  change |lam n * lam (n + a) * lam (n + 2 * a)| = 1
  rw [abs_mul, abs_mul, abs_lam, abs_lam, abs_lam]
  norm_num

lemma abs_liouville3_le_one (a n : ℕ) : |liouville3 a n| ≤ 1 := by
  rw [abs_liouville3]

lemma liouville3_prime_mul {a p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    liouville3 (a * p) (p * n) = -liouville3 a n := by
  unfold liouville3
  change lam (p * n) * lam (p * n + a * p) * lam (p * n + 2 * (a * p)) =
    -(lam n * lam (n + a) * lam (n + 2 * a))
  have h1 : p * n + a * p = p * (n + a) := by ring
  have h2 : p * n + 2 * (a * p) = p * (n + 2 * a) := by ring
  rw [h1, h2, lam_prime_mul hp (by omega), lam_prime_mul hp (by omega),
    lam_prime_mul hp (by omega)]
  ring

lemma primorialW_pos (w : ℕ) : 0 < primorialW w :=
  Finset.prod_pos fun _p hp => (Finset.mem_filter.mp hp).2.pos

lemma primorialW_ge_two {w : ℕ} (hw : 2 ≤ w) : 2 ≤ primorialW w := by
  have h2 : 2 ∈ (Finset.Icc 1 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hw⟩, Nat.prime_two⟩
  exact Nat.le_of_dvd (primorialW_pos w) (Finset.dvd_prod_of_mem id h2)

lemma prime_dvd_primorialW_iff {w p : ℕ} (hp : p.Prime) :
    p ∣ primorialW w ↔ p ≤ w := by
  unfold primorialW
  have hgen : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime) → (p ∣ ∏ q ∈ S, q ↔ p ∈ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [hp.ne_one]
    | insert q s hqs ih =>
      intro hS
      rw [Finset.prod_insert hqs, hp.dvd_mul,
        ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)),
        Finset.mem_insert, Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_insert_self q s))]
  rw [hgen _ (fun _ hq => (Finset.mem_filter.mp hq).2), Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨hp.one_lt.le, h⟩, hp⟩⟩

lemma coprime_primorialW_of_gt {w p : ℕ} (hp : p.Prime) (hgt : w < p) :
    Nat.Coprime p (primorialW w) := by
  rw [hp.coprime_iff_not_dvd, prime_dvd_primorialW_iff hp]
  omega

lemma mem_dyadicPrimes {m p : ℕ} :
    p ∈ dyadicPrimes m ↔ 2 ^ m < p ∧ p ≤ 2 ^ (m + 1) ∧ p.Prime := by
  simp [dyadicPrimes, Finset.mem_Ioc, and_assoc]

lemma dyadicPrimes_prod_pos (m : ℕ) : 0 < ∏ p ∈ dyadicPrimes m, p :=
  Finset.prod_pos fun _p hp => (mem_dyadicPrimes.mp hp).2.2.pos

lemma primesUpTo_two_pow_succ (m : ℕ) :
    primesUpTo (2 ^ (m + 1)) = primesUpTo (2 ^ m) ∪ dyadicPrimes m := by
  ext p
  simp only [primesUpTo, dyadicPrimes, Finset.mem_union, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_Ioc]
  have h1 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · rintro ⟨⟨h2, hhi⟩, hp⟩
    by_cases hle : p ≤ 2 ^ m
    · exact Or.inl ⟨⟨h2, hle⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
  · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hhi⟩, hp⟩)
    · exact ⟨⟨h2, hle.trans h1⟩, hp⟩
    · exact ⟨⟨hp.one_lt.le, hhi⟩, hp⟩

lemma disjoint_primesUpTo_dyadicPrimes (m : ℕ) :
    Disjoint (primesUpTo (2 ^ m)) (dyadicPrimes m) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
  have hb := (mem_dyadicPrimes.mp h2).1
  omega

lemma primorialW_two_pow_succ (m : ℕ) :
    primorialW (2 ^ (m + 1)) = primorialW (2 ^ m) * ∏ p ∈ dyadicPrimes m, p := by
  change ∏ p ∈ primesUpTo (2 ^ (m + 1)), p =
    (∏ p ∈ primesUpTo (2 ^ m), p) * ∏ p ∈ dyadicPrimes m, p
  rw [primesUpTo_two_pow_succ, Finset.prod_union (disjoint_primesUpTo_dyadicPrimes m)]

lemma prod_primes_Ioc_dvd_choose (P : ℕ) :
    (∏ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, p) ∣ Nat.choose (2 * P) P := by
  have h1 : ∀ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, p ∣ Nat.choose (2 * P) P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
    rcases Finset.mem_Ioc.mp hI with ⟨hPp, hp2P⟩
    have hmul : Nat.choose (2 * P) P * (P.factorial * P.factorial) = (2 * P).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show P ≤ 2 * P by omega)
      rw [show 2 * P - P = P by omega] at h
      simpa only [mul_assoc] using h
    have hdvd_top : p ∣ (2 * P).factorial := hpr.dvd_factorial.mpr hp2P
    have hndvd_fac : ¬ p ∣ P.factorial := by
      rw [hpr.dvd_factorial]; omega
    rw [← hmul] at hdvd_top
    rcases hpr.dvd_mul.mp hdvd_top with h1 | h2
    · exact h1
    · rcases hpr.dvd_mul.mp h2 with h3 | h3 <;> exact absurd h3 hndvd_fac
  exact Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) h1

lemma prod_primes_Ioc_le (P : ℕ) :
    ∏ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, p ≤ 4 ^ P := by
  have hpos : 0 < Nat.choose (2 * P) P := Nat.choose_pos (by omega)
  have hle1 : ∏ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, p ≤ Nat.choose (2 * P) P :=
    Nat.le_of_dvd hpos (prod_primes_Ioc_dvd_choose P)
  have hle2 : Nat.choose (2 * P) P ≤ 2 ^ (2 * P) := by
    rw [← Nat.sum_range_choose (2 * P)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpow : 2 ^ (2 * P) = 4 ^ P := by rw [pow_mul]; norm_num
  omega

lemma dyadicPrimes_prod_le (m : ℕ) : ∏ p ∈ dyadicPrimes m, p ≤ 4 ^ (2 ^ m) := by
  have heq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  simpa only [dyadicPrimes, heq] using prod_primes_Ioc_le (2 ^ m)

lemma primorialW_two_pow_le (m : ℕ) : primorialW (2 ^ m) ≤ 4 ^ (2 ^ m) := by
  induction m with
  | zero =>
    have h0 : primorialW 1 = 1 := by
      unfold primorialW
      have hemp : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
      rw [hemp, Finset.prod_empty]
    simp [h0]
  | succ k ih =>
    rw [primorialW_two_pow_succ]
    have hstep := dyadicPrimes_prod_le k
    calc
      primorialW (2 ^ k) * ∏ p ∈ dyadicPrimes k, p
        ≤ 4 ^ (2 ^ k) * 4 ^ (2 ^ k) := Nat.mul_le_mul ih hstep
      _ = 4 ^ (2 ^ k + 2 ^ k) := (pow_add 4 _ _).symm
      _ = 4 ^ (2 ^ (k + 1)) := by congr 1; ring

lemma dyadicPrimes_log_sum_le (m : ℕ) :
    ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ dyadicPrimes m, p : ℕ) : ℝ) := by
    exact_mod_cast dyadicPrimes_prod_pos m
  have hlog_prod : ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) =
      Real.log ((∏ p ∈ dyadicPrimes m, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.ne_zero
  rw [hlog_prod]
  have hle : ((∏ p ∈ dyadicPrimes m, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 ^ m) := by
    exact_mod_cast dyadicPrimes_prod_le m
  calc
    Real.log ((∏ p ∈ dyadicPrimes m, p : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ (2 ^ m)) :=
      Real.log_le_log hprod_pos hle
    _ = ((2 ^ m : ℕ) : ℝ) * Real.log 4 := Real.log_pow 4 (2 ^ m)
    _ ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
      have h4 : Real.log (4 : ℝ) ≤ 2 := by
        have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      nlinarith [h4, Nat.cast_nonneg (α := ℝ) (2 ^ m)]

lemma fLog3_sub_logW_le {x : ℝ} (hx : 3 ≤ x) (a : ℕ) :
    |fLog3 x a - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logW ⌊x⌋₊ n * liouville3 a n| ≤
      1 / Real.log x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hHpos : 0 < logH N := logH_pos hN1
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hH_ge : Real.log x ≤ logH N := by
    have h1 : Real.log x ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      refine Real.log_le_log (by linarith) ?_
      push_cast; linarith
    exact h1.trans (logH_ge_log_succ hN1)
  have hH_le : logH N ≤ Real.log x + 1 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
    linarith [logH_le_log_add_one hN1]
  have hrew :
      fLog3 x a - ∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n =
        (1 / Real.log x - 1 / logH N) * ∑ n ∈ Finset.Icc 1 N, liouville3 a n / (n : ℝ) := by
    unfold fLog3 logW
    rw [sub_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrew, abs_mul]
  have hsum_le : |∑ n ∈ Finset.Icc 1 N, liouville3 a n / (n : ℝ)| ≤ logH N := by
    calc
      |∑ n ∈ Finset.Icc 1 N, liouville3 a n / (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 N, |liouville3 a n / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
          rw [abs_div, abs_liouville3, abs_of_pos hn_pos, one_div]
      _ = logH N := rfl
  have hdiff_nn : 0 ≤ 1 / Real.log x - 1 / logH N := by
    have h1 : 1 / logH N ≤ 1 / Real.log x := one_div_le_one_div_of_le hlog_pos hH_ge
    linarith
  rw [abs_of_nonneg hdiff_nn]
  calc
    (1 / Real.log x - 1 / logH N) * |∑ n ∈ Finset.Icc 1 N, liouville3 a n / (n : ℝ)|
      ≤ (1 / Real.log x - 1 / logH N) * logH N :=
        mul_le_mul_of_nonneg_left hsum_le hdiff_nn
    _ = (logH N - Real.log x) / Real.log x := by
        field_simp [hlog_pos.ne', hHpos.ne']
    _ ≤ 1 / Real.log x :=
        div_le_div_of_nonneg_right (by linarith) hlog_pos.le

lemma abs_fLog3_le {x : ℝ} (hx : 3 ≤ x) (a : ℕ) : |fLog3 x a| ≤ 1 + 1 / Real.log x := by
  have h1 := fLog3_sub_logW_le hx a
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h2 : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logW ⌊x⌋₊ n * liouville3 a n| ≤ 1 := by
    calc
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logW ⌊x⌋₊ n * liouville3 a n|
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |logW ⌊x⌋₊ n * liouville3 a n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logW ⌊x⌋₊ n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (logW_nonneg _ n hN1), abs_liouville3, mul_one]
      _ = 1 := sum_logW hN1
  have htri := abs_sub_abs_le_abs_sub (fLog3 x a)
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logW ⌊x⌋₊ n * liouville3 a n)
  linarith

/-! ### Section 2: Truncated logarithmic measure on `(A, N]` -/

/-- Harmonic sum on the half-open interval `(A, N]`. -/
def logHIoc (A N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹

/-- Normalized logarithmic weights on `(A, N]`. -/
def logWIoc (A N n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ / logHIoc A N

lemma logHIoc_eq_sub {A N : ℕ} (hAN : A ≤ N) : logHIoc A N = logH N - logH A := by
  unfold logHIoc logH
  have hu : Finset.Icc 1 N = Finset.Icc 1 A ∪ Finset.Ioc A N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc 1 A) (Finset.Ioc A N) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hu, Finset.sum_union hd, add_sub_cancel_left]

lemma logHIoc_pos {A N : ℕ} (hAN : A < N) : 0 < logHIoc A N := by
  unfold logHIoc
  refine Finset.sum_pos (fun n hn => ?_) ⟨N, Finset.mem_Ioc.mpr ⟨hAN, le_rfl⟩⟩
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))

lemma logWIoc_nonneg {A N : ℕ} (hAN : A < N) (n : ℕ) : 0 ≤ logWIoc A N n :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (logHIoc_pos hAN).le

lemma sum_logWIoc {A N : ℕ} (hAN : A < N) :
    ∑ n ∈ Finset.Ioc A N, logWIoc A N n = 1 := by
  unfold logWIoc
  rw [← Finset.sum_div]
  exact div_self (logHIoc_pos hAN).ne'

lemma logHIoc_ge_log_div {A N : ℕ} (hAN : A ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) ≤ logHIoc A N := by
  induction N with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0; simp [logHIoc]
  | succ k ih =>
    rcases eq_or_lt_of_le hAN with rfl | hlt
    · simp [logHIoc]
    · have hAk : A ≤ k := by omega
      have hih := ih hAk
      have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div h2.ne' h1.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos h2 h1)
        have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [h1.ne']; ring
        linarith
      unfold logHIoc at hih ⊢
      rw [hIoc, Finset.sum_insert (by simp)]
      linarith

lemma logHIoc_le_log_div {A N : ℕ} (hA : 1 ≤ A) (hAN : A ≤ N) :
    logHIoc A N ≤ Real.log (N : ℝ) - Real.log (A : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hAN with rfl | hlt
    · simp [logHIoc]
    · have hAk : A ≤ k := by omega
      have hih := ih hAk
      have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hle
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      unfold logHIoc at hih ⊢
      rw [hIoc, Finset.sum_insert (by simp)]
      linarith

lemma sum_inv_mul_succ_Ioc (A B : ℕ) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, ((k : ℝ) * ((k : ℝ) + 1))⁻¹ =
      ((A + 1 : ℕ) : ℝ)⁻¹ - ((B + 1 : ℕ) : ℝ)⁻¹ := by
  induction B with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · have hAm : A ≤ m := by omega
      have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih hAm]
      have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1, h2]
      ring

/-- Sharp shift invariance on `(A, N]`: error `3 * r / (A * logHIoc A N)`. -/
lemma log_shift_diff_Ioc {A N r : ℕ} (hA : 1 ≤ A) (hAN : A < N)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ Finset.Ioc A N, logWIoc A N n * f (n + r) -
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n * f n| ≤
      (3 * (r : ℝ)) / ((A : ℝ) * logHIoc A N) := by
  have hHpos : 0 < logHIoc A N := logHIoc_pos hAN
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  suffices hraw :
      |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f (n + r) -
        ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f n| ≤ 3 * (r : ℝ) / (A : ℝ) by
    have heq :
        ∑ n ∈ Finset.Ioc A N, logWIoc A N n * f (n + r) -
          ∑ n ∈ Finset.Ioc A N, logWIoc A N n * f n =
        (∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f (n + r) -
          ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f n) / logHIoc A N := by
      unfold logWIoc; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_div]
    rw [heq, abs_div, abs_of_pos hHpos, ← div_div]
    exact div_le_div_of_nonneg_right hraw hHpos.le
  have htail : ∀ (u v : ℕ) (g : ℕ → ℝ), A ≤ u → (∀ m, |g m| ≤ 1) →
      |∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹ * g n| ≤
        ((Finset.Ioc u v).card : ℝ) / (A : ℝ) := by
    intro u v g hu hg
    calc
      |∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹ * g n|
        ≤ ∑ n ∈ Finset.Ioc u v, |(n : ℝ)⁻¹ * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Ioc u v, (A : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hAn : (A : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show A ≤ n by have := (Finset.mem_Ioc.mp hn).1; omega)
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
          have hinv : (n : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ := inv_anti₀ hApos hAn
          have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
          nlinarith [hinv, hinv_nn, hg n, abs_nonneg (g n)]
      _ = ((Finset.Ioc u v).card : ℝ) / (A : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  by_cases hNr : N - A ≤ r
  · have h1 := htail A N (fun n => f (n + r)) le_rfl (fun n => hf (n + r))
    have h2 := htail A N f le_rfl hf
    have hcard : ((Finset.Ioc A N).card : ℝ) ≤ (r : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast hNr
    have h1' : |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f (n + r)| ≤ (r : ℝ) / (A : ℝ) :=
      h1.trans (div_le_div_of_nonneg_right hcard hApos.le)
    have h2' : |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f n| ≤ (r : ℝ) / (A : ℝ) :=
      h2.trans (div_le_div_of_nonneg_right hcard hApos.le)
    have htri := abs_sub (∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f (n + r))
      (∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f n)
    have hrA_nn : 0 ≤ (r : ℝ) / (A : ℝ) := by positivity
    have h3eq : 3 * (r : ℝ) / (A : ℝ) = 3 * ((r : ℝ) / (A : ℝ)) := by ring
    linarith
  · have hrlt : r < N - A := Nat.lt_of_not_ge hNr
    have hsplit1 :
        ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f (n + r) =
          (∑ k ∈ Finset.Ioc A (N - r), (k : ℝ)⁻¹ * f (k + r)) +
          ∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r) := by
      have hu : Finset.Ioc A N = Finset.Ioc A (N - r) ∪ Finset.Ioc (N - r) N := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc A (N - r)) (Finset.Ioc (N - r) N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    have hsplit2 :
        ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * f n =
          (∑ n ∈ Finset.Ioc A (A + r), (n : ℝ)⁻¹ * f n) +
          ∑ k ∈ Finset.Ioc A (N - r), ((k + r : ℕ) : ℝ)⁻¹ * f (k + r) := by
      have hu : Finset.Ioc A N = Finset.Ioc A (A + r) ∪ Finset.Ioc (A + r) N := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc A (A + r)) (Finset.Ioc (A + r) N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
      congr 1
      symm
      refine Finset.sum_nbij (fun k => k + r) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro k1 _ k2 _ heq; dsimp only at heq; omega
      · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
        exact ⟨m - r, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k _; rfl
    rw [hsplit1, hsplit2]
    have hrew :
        ((∑ k ∈ Finset.Ioc A (N - r), (k : ℝ)⁻¹ * f (k + r)) +
          ∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r)) -
        ((∑ n ∈ Finset.Ioc A (A + r), (n : ℝ)⁻¹ * f n) +
          ∑ k ∈ Finset.Ioc A (N - r), ((k + r : ℕ) : ℝ)⁻¹ * f (k + r)) =
        (∑ k ∈ Finset.Ioc A (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)) +
        (∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r)) -
        (∑ n ∈ Finset.Ioc A (A + r), (n : ℝ)⁻¹ * f n) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hmid :
        |∑ k ∈ Finset.Ioc A (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)| ≤
          (r : ℝ) / (A : ℝ) := by
      calc
        |∑ k ∈ Finset.Ioc A (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)|
          ≤ ∑ k ∈ Finset.Ioc A (N - r), |((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc A (N - r), (r : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              exact_mod_cast (show 0 < k by have := (Finset.mem_Ioc.mp hk).1; omega)
            have hkr_pos : (0 : ℝ) < ((k + r : ℕ) : ℝ) := by positivity
            have hsub_eq : (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ =
                (r : ℝ) / ((k : ℝ) * ((k + r : ℕ) : ℝ)) := by
              push_cast; field_simp [hk_pos.ne', hkr_pos.ne']; ring
            have hsub_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ := by
              rw [hsub_eq]; positivity
            rw [abs_mul, abs_of_nonneg hsub_nn]
            have hle1 : ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * |f (k + r)| ≤
                (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ := by
              nlinarith [hsub_nn, hf (k + r), abs_nonneg (f (k + r))]
            refine hle1.trans ?_
            rw [hsub_eq, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
            have hge : (k : ℝ) + 1 ≤ ((k + r : ℕ) : ℝ) := by
              push_cast; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hrpos]
            exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge hk_pos.le)
        _ = (r : ℝ) * (((A + 1 : ℕ) : ℝ)⁻¹ - ((N - r + 1 : ℕ) : ℝ)⁻¹) := by
            rw [← Finset.mul_sum, sum_inv_mul_succ_Ioc A (N - r) (by omega)]
        _ ≤ (r : ℝ) * (A : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
            have hinv : ((A + 1 : ℕ) : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ :=
              inv_anti₀ hApos (by exact_mod_cast (by omega : A ≤ A + 1))
            linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N - r + 1))]
        _ = (r : ℝ) / (A : ℝ) := (div_eq_mul_inv _ _).symm
    have hend1 : |∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r)| ≤ (r : ℝ) / (A : ℝ) := by
      have h := htail (N - r) N (fun k => f (k + r)) (by omega) (fun k => hf (k + r))
      have hc : (Finset.Ioc (N - r) N).card = r := by rw [Nat.card_Ioc]; omega
      rwa [hc] at h
    have hend2 : |∑ n ∈ Finset.Ioc A (A + r), (n : ℝ)⁻¹ * f n| ≤ (r : ℝ) / (A : ℝ) := by
      have h := htail A (A + r) f le_rfl hf
      have hc : (Finset.Ioc A (A + r)).card = r := by rw [Nat.card_Ioc]; omega
      rwa [hc] at h
    have htri1 := abs_sub
      ((∑ k ∈ Finset.Ioc A (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)) +
        ∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r))
      (∑ n ∈ Finset.Ioc A (A + r), (n : ℝ)⁻¹ * f n)
    have htri2 := abs_add_le
      (∑ k ∈ Finset.Ioc A (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r))
      (∑ k ∈ Finset.Ioc (N - r) N, (k : ℝ)⁻¹ * f (k + r))
    have h3eq : 3 * (r : ℝ) / (A : ℝ) = 3 * ((r : ℝ) / (A : ℝ)) := by ring
    linarith

lemma rvEnt_shift_diff_Ioc {α : Type*} [Fintype α] [DecidableEq α] {A N r : ℕ}
    (hA : 1 ≤ A) (hAN : A < N) (Y : ℕ → α) :
    |rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => Y (n + r)) -
      rvEnt (Finset.Ioc A N) (logWIoc A N) Y| ≤
      2 * (Fintype.card α : ℝ) * Real.sqrt (3 * (r : ℝ) / ((A : ℝ) * logHIoc A N)) := by
  have hw := fun n (_ : n ∈ Finset.Ioc A N) => logWIoc_nonneg hAN n
  have hs := sum_logWIoc hAN
  refine abs_shannonEnt_sub_le _ _
    (fun a => push_nonneg _ _ hw _ a) (fun a => push_le_one _ _ hw hs _ a)
    (fun a => push_nonneg _ _ hw _ a) (fun a => push_le_one _ _ hw hs _ a) ?_
  intro a
  have h1 : push (Finset.Ioc A N) (logWIoc A N) (fun n => Y (n + r)) a =
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n * (if Y (n + r) = a then (1 : ℝ) else 0) := by
    unfold push; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have h2 : push (Finset.Ioc A N) (logWIoc A N) Y a =
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n * (if Y n = a then (1 : ℝ) else 0) := by
    unfold push; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [h1, h2]
  exact log_shift_diff_Ioc hA hAN (fun n => if Y n = a then (1 : ℝ) else 0)
    (fun n => by split_ifs <;> norm_num)

/-- Residue-class near-uniformity on `(A, N]` via shift invariance across all `s : Fin M`. -/
lemma push_mod_near_unif_Ioc {M A N : ℕ} (hM : 1 ≤ M) (hA : 1 ≤ A) (hAN : A < N) (r : Fin M) :
    |push (Finset.Ioc A N) (logWIoc A N) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)) r -
      (M : ℝ)⁻¹| ≤ (3 * (M : ℝ)) / ((A : ℝ) * logHIoc A N) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hAH_pos : 0 < (A : ℝ) * logHIoc A N := mul_pos (by exact_mod_cast hA) (logHIoc_pos hAN)
  let X : ℕ → Fin M := fun n => ⟨n % M, Nat.mod_lt n (by omega)⟩
  let p : Fin M → ℝ := push (Finset.Ioc A N) (logWIoc A N) X
  have hp_sum : ∑ s : Fin M, p s = 1 := by
    dsimp [p]; rw [sum_push, sum_logWIoc hAN]
  have hpair : ∀ s : Fin M, |p r - p s| ≤ (3 * (M : ℝ)) / ((A : ℝ) * logHIoc A N) := by
    intro s
    let d : ℕ := (s.1 + (M - r.1)) % M
    have hd_lt : d < M := Nat.mod_lt _ (by omega)
    have hiff : ∀ n : ℕ, (n + d) % M = s.1 ↔ n % M = r.1 := by
      intro n
      have h1 : (n + d) % M = (n % M + (s.1 + (M - r.1))) % M := by
        dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod]
      rw [h1]
      have hr : r.1 < M := r.2
      have hs : s.1 < M := s.2
      have hn : n % M < M := Nat.mod_lt n (by omega)
      constructor
      · intro hmod
        have h2 : (n % M + s.1 + (M - r.1)) % M = s.1 := by
          simpa [Nat.add_assoc] using hmod
        by_cases hge : r.1 ≤ n % M
        · have h3 : n % M + s.1 + (M - r.1) = (n % M - r.1 + s.1) + M := by omega
          rw [h3, Nat.add_mod_right] at h2
          by_cases hlt : n % M - r.1 + s.1 < M
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · have h4 : n % M - r.1 + s.1 = (n % M - r.1 + s.1 - M) + M := by omega
            rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have h3 : n % M + s.1 + (M - r.1) = n % M + (M - r.1) + s.1 := by omega
          rw [h3] at h2
          by_cases hlt : n % M + (M - r.1) + s.1 < M
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · have h4 : n % M + (M - r.1) + s.1 = (n % M + (M - r.1) + s.1 - M) + M := by omega
            rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · intro heq
        rw [heq]
        have h3 : r.1 + (s.1 + (M - r.1)) = s.1 + M := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    have hpr_eq : p r =
        ∑ n ∈ Finset.Ioc A N, logWIoc A N n * (if (n + d) % M = s.1 then (1 : ℝ) else 0) := by
      dsimp [p, push, X]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfeq : (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M) = r ↔ n % M = r.1 :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases hn : n % M = r.1
      · rw [ite_eq_left (hfeq.mpr hn), ite_eq_left ((hiff n).mpr hn), mul_one]
      · rw [ite_eq_right (mt hfeq.mp hn), ite_eq_right (mt (hiff n).mp hn), mul_zero]
    have hps_eq : p s =
        ∑ n ∈ Finset.Ioc A N, logWIoc A N n * (if n % M = s.1 then (1 : ℝ) else 0) := by
      dsimp [p, push, X]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfeq : (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M) = s ↔ n % M = s.1 :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases hn : n % M = s.1
      · rw [ite_eq_left (hfeq.mpr hn), ite_eq_left hn, mul_one]
      · rw [ite_eq_right (mt hfeq.mp hn), ite_eq_right hn, mul_zero]
    rw [hpr_eq, hps_eq]
    refine (log_shift_diff_Ioc (r := d) hA hAN (fun n => if n % M = s.1 then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hAH_pos.le
    have hle : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_lt.le
    linarith
  have hrew : p r - (M : ℝ)⁻¹ = (M : ℝ)⁻¹ * ∑ s : Fin M, (p r - p s) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hp_sum, mul_sub, inv_mul_cancel_left₀ hMpos.ne', mul_one]
  change |p r - (M : ℝ)⁻¹| ≤ _
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
  calc
    (M : ℝ)⁻¹ * |∑ s : Fin M, (p r - p s)|
      ≤ (M : ℝ)⁻¹ * ∑ s : Fin M, |p r - p s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hMpos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _s : Fin M, ((3 * (M : ℝ)) / ((A : ℝ) * logHIoc A N)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hpair s) (inv_nonneg.mpr hMpos.le)
    _ = (3 * (M : ℝ)) / ((A : ℝ) * logHIoc A N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hMpos.ne']

/-- Entropy deficit of `n % M` on `(A, N]`. -/
lemma log_mod_ent_deficit_Ioc {M A N : ℕ} (hM : 1 ≤ M) (hA : 1 ≤ A) (hAN : A < N) :
    Real.log (M : ℝ) -
      rvEnt (Finset.Ioc A N) (logWIoc A N) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)) ≤
      2 * (M : ℝ) * Real.sqrt (3 * (M : ℝ) / ((A : ℝ) * logHIoc A N)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hw := fun n (_ : n ∈ Finset.Ioc A N) => logWIoc_nonneg hAN n
  have hs := sum_logWIoc hAN
  let u : Fin M → ℝ := fun _ => (M : ℝ)⁻¹
  have hu_ent : shannonEnt Finset.univ u = Real.log (M : ℝ) := by
    unfold shannonEnt u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
    field_simp [hMpos.ne']
  have hdiff := abs_shannonEnt_sub_le u
    (push (Finset.Ioc A N) (logWIoc A N) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)))
    (fun _ => inv_nonneg.mpr hMpos.le)
    (fun _ => inv_le_one_of_one_le₀ (by exact_mod_cast hM))
    (fun r => push_nonneg _ _ hw _ r)
    (fun r => push_le_one _ _ hw hs _ r)
    (fun r => by rw [abs_sub_comm]; exact push_mod_near_unif_Ioc hM hA hAN r)
  rw [hu_ent, Fintype.card_fin] at hdiff
  exact (le_abs_self _).trans hdiff

/-- Truncating `(1 - p * 1_{p ∣ n}) * f n` from `[1, N]` to `(A, N]` costs at most
`5 * logH A / logH N` whenever `logH A ≤ logHIoc A N`, uniformly in `p ≥ 1`. -/
lemma log_trunc_prime_indicator_diff {p A N : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hAN : A < N)
    (hH : logH A ≤ logHIoc A N) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    let g : ℕ → ℝ := fun n => (1 - if p ∣ n then (p : ℝ) else 0) * f n
    |∑ n ∈ Finset.Icc 1 N, logW N n * g n -
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g n| ≤
      5 * logH A / logH N := by
  intro g
  have hN1 : 1 ≤ N := by omega
  have hHN_pos : 0 < logH N := logH_pos hN1
  have hHA_pos : 0 < logH A := logH_pos hA
  have hHI_pos : 0 < logHIoc A N := logHIoc_pos hAN
  have hsplit : logH N = logH A + logHIoc A N := by
    linarith [logHIoc_eq_sub (show A ≤ N by omega)]
  have hmul_sum : ∀ B : ℕ, ∑ n ∈ (Finset.Icc 1 B).filter (fun n => p ∣ n),
      (p : ℝ) / (n : ℝ) = logH (B / p) := by
    intro B
    unfold logH
    symm
    refine Finset.sum_nbij (fun k => p * k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      exact (Nat.mul_le_mul_left p hkB).trans (Nat.mul_div_le B p)
    · intro k1 _ k2 _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) heq
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, ⟨k, rfl⟩⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnB⟩
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0; have hk0' : k = 0 := by omega
        rw [hk0', mul_zero] at hn1; omega
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by linarith)
    · intro k _
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      push_cast; field_simp [hp_pos.ne']
  have hlogH_mono : ∀ u v : ℕ, u ≤ v → logH u ≤ logH v := fun u v huv =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans huv⟩)
      (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  have hbound_Icc : ∀ B : ℕ, |∑ n ∈ Finset.Icc 1 B, (n : ℝ)⁻¹ * g n| ≤ 2 * logH B := by
    intro B
    calc
      |∑ n ∈ Finset.Icc 1 B, (n : ℝ)⁻¹ * g n|
        ≤ ∑ n ∈ Finset.Icc 1 B, |(n : ℝ)⁻¹ * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 B, ((n : ℝ)⁻¹ + if p ∣ n then (p : ℝ) / (n : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp [g]
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          have h1 : |1 - if p ∣ n then (p : ℝ) else 0| ≤ 1 + if p ∣ n then (p : ℝ) else 0 := by
            split_ifs
            · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              rw [abs_of_nonpos (by linarith)]; linarith
            · norm_num
          have h2 : (n : ℝ)⁻¹ * (|1 - if p ∣ n then (p : ℝ) else 0| * |f n|) ≤
              (n : ℝ)⁻¹ * (1 + if p ∣ n then (p : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
            nlinarith [h1, hf n, abs_nonneg (1 - if p ∣ n then (p : ℝ) else 0), abs_nonneg (f n)]
          refine h2.trans ?_
          split_ifs <;> ring_nf <;> exact le_rfl
      _ = logH B + logH (B / p) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, hmul_sum]; rfl
      _ ≤ 2 * logH B := by linarith [hlogH_mono (B / p) B (Nat.div_le_self B p)]
  have hbound_Ioc : |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n| ≤ 2 * logHIoc A N + logH A := by
    have hsub : Finset.Ioc A N ⊆ Finset.Icc 1 N := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    calc
      |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n|
        ≤ ∑ n ∈ Finset.Ioc A N, |(n : ℝ)⁻¹ * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc A N, ((n : ℝ)⁻¹ + if p ∣ n then (p : ℝ) / (n : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp [g]
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          have h1 : |1 - if p ∣ n then (p : ℝ) else 0| ≤ 1 + if p ∣ n then (p : ℝ) else 0 := by
            split_ifs
            · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              rw [abs_of_nonpos (by linarith)]; linarith
            · norm_num
          have h2 : (n : ℝ)⁻¹ * (|1 - if p ∣ n then (p : ℝ) else 0| * |f n|) ≤
              (n : ℝ)⁻¹ * (1 + if p ∣ n then (p : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
            nlinarith [h1, hf n, abs_nonneg (1 - if p ∣ n then (p : ℝ) else 0), abs_nonneg (f n)]
          refine h2.trans ?_
          split_ifs <;> ring_nf <;> exact le_rfl
      _ = logHIoc A N + ∑ n ∈ (Finset.Ioc A N).filter (fun n => p ∣ n), (p : ℝ) / (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]; rfl
      _ ≤ logHIoc A N + logH (N / p) := by
          rw [← hmul_sum N]
          refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hn).1,
              (Finset.mem_filter.mp hn).2⟩)
            (fun n _ _ => by positivity))
      _ ≤ logHIoc A N + logH N := by linarith [hlogH_mono (N / p) N (Nat.div_le_self N p)]
      _ = 2 * logHIoc A N + logH A := by linarith
  have hS_split :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * g n =
        (∑ n ∈ Finset.Icc 1 A, (n : ℝ)⁻¹ * g n) + ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n := by
    have hu : Finset.Icc 1 N = Finset.Icc 1 A ∪ Finset.Ioc A N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 A) (Finset.Ioc A N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hrew :
      ∑ n ∈ Finset.Icc 1 N, logW N n * g n - ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g n =
        (∑ n ∈ Finset.Icc 1 A, (n : ℝ)⁻¹ * g n) / logH N -
        (logH A / (logH N * logHIoc A N)) * ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n := by
    unfold logW logWIoc
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hS_split]
    field_simp [hHN_pos.ne', hHI_pos.ne']
    rw [hsplit]; ring
  rw [hrew]
  have htri := abs_sub
    ((∑ n ∈ Finset.Icc 1 A, (n : ℝ)⁻¹ * g n) / logH N)
    ((logH A / (logH N * logHIoc A N)) * ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n)
  have ht1 : |(∑ n ∈ Finset.Icc 1 A, (n : ℝ)⁻¹ * g n) / logH N| ≤ 2 * logH A / logH N := by
    rw [abs_div, abs_of_pos hHN_pos]
    exact div_le_div_of_nonneg_right (hbound_Icc A) hHN_pos.le
  have ht2 : |(logH A / (logH N * logHIoc A N)) * ∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n| ≤
      3 * logH A / logH N := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < logH A / (logH N * logHIoc A N))]
    have h1 : (logH A / (logH N * logHIoc A N)) * |∑ n ∈ Finset.Ioc A N, (n : ℝ)⁻¹ * g n| ≤
        (logH A / (logH N * logHIoc A N)) * (3 * logHIoc A N) :=
      mul_le_mul_of_nonneg_left (by linarith [hbound_Ioc, hH]) (by positivity)
    have h2 : (logH A / (logH N * logHIoc A N)) * (3 * logHIoc A N) =
        3 * logH A / logH N := by field_simp [hHN_pos.ne', hHI_pos.ne']
    linarith
  have h5 : 5 * logH A / logH N = 2 * logH A / logH N + 3 * logH A / logH N := by ring
  linarith

end

end MrtTt2018
