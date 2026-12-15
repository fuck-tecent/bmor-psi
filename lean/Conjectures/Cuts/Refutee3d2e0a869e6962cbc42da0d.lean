import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
namespace Oblique47

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

def rows (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rows f i ||| f i

def squares (f : ℕ → ℕ) := rows (fun i => rows (fun j => f ((32*i+j)^2)) 32) 34

def left := rows (fun y => squares (fun z => 1 <<< z) <<< (47*y^2)) 111
def right := rows (fun y => squares (fun z => (1 <<< 1147184) >>> z) >>> (47*y^2)) 157

def divisors : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 47, 53, 59, 61, 71, 79, 83, 89, 97, 101, 103, 107, 131, 149, 157, 173, 191, 197, 239, 241, 263, 271, 283, 307, 313, 331, 353, 383, 487]

def bad : List ℕ → ℕ
  | [] => 1 <<< 399628
  | d::ds => bad ds ||| compRow 573592 (4*d) ||| shiftCompRow 573592 1147184 (4*d)

def candidates := left &&& right &&& repMask 4 18 &&& ((1 <<< 573592) - 1)

theorem cert : candidates &&& bad divisors = candidates := by decide +kernel
theorem rowBit {f : ℕ → ℕ} {i n t : ℕ} (hi : i < n) (h : (f i).testBit t = true) :
    (rows f n).testBit t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · exact .inr (e ▸ h)
    · exact .inl (ih (by omega))

theorem sqBit {f : ℕ → ℕ} {i t : ℕ} (hi : i < 1088) (h : (f (i^2)).testBit t = true) :
    (squares f).testBit t = true := by
  unfold squares
  apply rowBit (i := i / 32) (by omega)
  apply rowBit (i := i % 32) (by omega)
  rwa [Nat.div_add_mod]

theorem form {p : ℕ} {x y : ℤ} (h : (p:ℤ) = x^2+x*y+12*y^2) :
    4*p = (2*x+y).natAbs^2 + 47*y.natAbs^2 := by
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [Int.natAbs_sq, Int.natAbs_sq, h]
  ring

theorem marks {p q a b c d : ℕ} (hp : 4*p = a^2+47*b^2) (hq : 4*q = c^2+47*d^2)
    (hs : p+q = 286796) (hlt : p < q) : (bad divisors).testBit (4*p) = true := by
  have ha : a < 1088 := by nlinarith
  have hb : b < 111 := by nlinarith
  have hc : c < 1088 := by nlinarith
  have hd : d < 157 := by nlinarith
  have l : left.testBit (4*p) = true := by
    unfold left
    apply rowBit hb
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, sqBit ha ?_⟩
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    omega
  have r : right.testBit (4*p) = true := by
    unfold right
    apply rowBit hd
    rw [Nat.testBit_shiftRight]
    apply sqBit hc
    rw [Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    omega
  have m : candidates.testBit (4*p) = true := by
    simp only [candidates, Nat.testBit_and, l, r, testBit_repMask 4 (by omega),
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial,trivial⟩, dvd_mul_right 4 p, by omega⟩, by omega⟩
  have e := congrArg (fun w : ℕ => w.testBit (4*p)) cert
  change (candidates &&& bad divisors).testBit (4*p) = _ at e
  rw [Nat.testBit_and, m, Bool.true_and] at e
  exact e

theorem unique {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hs : p+q = 286796) (hlt : p < q) (ds : List ℕ)
    (ok : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 500) (h : (bad ds).testBit (4*p) = true) :
    p = 99907 := by
  induction ds with
  | nil =>
    rw [bad, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega
  | cons d ds ih =>
    obtain ⟨lo,hi⟩ := ok d (by simp)
    simp only [bad, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ih (fun a ha => ok a (by simp [ha])) h
    · simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        testBit_repMask (4*d) (by omega)] at h
      obtain ⟨le, dv, _⟩ := h
      have dd := (Nat.dvd_sub_iff_left le (dvd_mul_left (4*d) 2)).mp dv
      exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left (by omega) dd)
        lo (by omega) hp).elim
    · have dd := dvd_sub_of_testBit_shiftCompRow (by omega) (by omega) h
      rw [show 1147184 - 4*p = 4*q by omega] at dd
      exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left (by omega) dd)
        lo (by omega) hq).elim

theorem sumEq {p q n : ℕ} (hp : p < q) (hq : q < n)
    (h : p*(n-p) = q*(n-q)) : p+q = n := by
  have ht : (q-p)*(p+q) = (q-p)*n := by
    rw [Nat.mul_sub, Nat.mul_sub] at h
    have h1 := Nat.mul_le_mul_left p (hp.trans hq).le
    have h2 := Nat.mul_le_mul_left q hq.le
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) ht

end Oblique47

open Oblique47

theorem Conjectures.Cuts.Refutee3d2e0a869e6962cbc42da0d : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := (Finset.Icc 7 (3*k)).filter (fun d => Nat.Prime d ∧ d % 4 = 3 ∧ ¬ d ∣ n)
      let R := fun d p : ℕ => ∃ x y : ℤ, (p:ℤ) = x^2 + x*y + (((d+1)/4:ℕ):ℤ)*y^2
      D.Nonempty ∧ ∀ d ∈ D, ∃ S : Finset ℕ, S ⊆ P ∧ 2 ≤ S.card ∧
        ∀ p ∈ S, R d p ∧ ∃ q ∈ P, p < q ∧ R d q ∧ p*(n-p) = q*(n-q)) := by
  intro H
  have h := (H 286796 (by omega) ⟨143398, by omega⟩).2
  obtain ⟨S, sub, sz, prop⟩ := h 47 (by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hl : 16 ≤ Nat.log 2 286796 := Nat.le_log_of_pow_le (by omega) (by norm_num)
    exact ⟨⟨by omega, by omega⟩, by norm_num, by norm_num, by omega⟩)
  have one : ∀ p ∈ S, p = 99907 := by
    intro p ps
    obtain ⟨⟨x,y,hx⟩, q, hq, lt, ⟨u,v,hu⟩, he⟩ := prop p ps
    obtain ⟨hq', _, pq⟩ := Finset.mem_filter.mp hq
    have pp := (Finset.mem_filter.mp (sub ps)).2.2
    have hs := sumEq lt (Finset.mem_range.mp hq') he
    exact Oblique47.unique pp pq hs lt divisors (by decide) (marks (form hx) (form hu) hs lt)
  have small : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    (one a ha).trans (one b hb).symm
  omega
