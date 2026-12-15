import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CubicRail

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

def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2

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

theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def marked : List ℕ → ℕ
  | [] => compMask 500 21
  | d :: ds => marked ds ||| (if 2 ≤ d ∧ d ≤ 700 then shiftCompRow 500 503222 d else 0)

theorem marked_sound {t : ℕ} (ht : t < 500) (hp : Nat.Prime t)
    (hq : Nat.Prime (503222 - t)) (ds : List ℕ) :
    (marked ds).testBit t ≠ true := by
  induction ds with
  | nil => exact fun h => not_prime_of_testBit_compMask 21 h hp
  | cons d ds ih =>
    rw [marked, Nat.testBit_or, Ne, Bool.or_eq_true]
    rintro (h | h)
    · exact ih h
    · split at h
      · rename_i hd
        exact not_prime_sub_of_testBit_shiftCompRow hd.1 (by omega) h hq
      · simp at h

def rows : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,41,43,53,79,89,151,211,263,283,419,461,487,587,607,677]

theorem certificate : marked rows % 2 ^ 500 = 2 ^ 500 - 1 := by rfl

theorem exclude {t : ℕ} (ht : t < 500) (hp : Nat.Prime t)
    (hq : Nat.Prime (503222 - t)) : False := by
  apply marked_sound ht hp hq rows
  have hh := congrArg (fun z : ℕ => z.testBit t) certificate
  change (marked rows % 2 ^ 500).testBit t = (2 ^ 500 - 1 : ℕ).testBit t at hh
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, ht,
    decide_true, Bool.true_and, Bool.and_true] using hh

theorem block (x : ℕ → ℚ) {l r : ℕ}
    (h : ∀ i, l ≤ i → i < r → x (i+1) = x i) :
    ∀ i, l ≤ i → i ≤ r → x i = x l := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro; rfl
  | succ i hi ih =>
    intro hu
    exact (h i hi hu).trans (ih (by omega))

def cost (x : ℕ → ℚ) (i : ℕ) : ℚ := (x i)^3 + (1-x i)^3

theorem floorCost (x : ℕ → ℚ) (l r : ℕ) :
    ((r-l : ℕ) : ℚ) / 4 ≤ ∑ i ∈ Finset.Ico l r, cost x i := by
  calc
    _ = ∑ _i ∈ Finset.Ico l r, (1/4 : ℚ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      unfold cost
      linarith only [sq_nonneg (2 * x i - 1)]

theorem fullCost (x : ℕ → ℚ) (l r : ℕ)
    (h : ∀ i, l ≤ i → i < r → x i = 1 ∨ x i = 0) :
    (∑ i ∈ Finset.Ico l r, cost x i) = ((r-l : ℕ) : ℚ) := by
  calc
    _ = ∑ _i ∈ Finset.Ico l r, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
      rcases h i hl hr with he | he <;> simp [cost, he]
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

end CubicRail

open CubicRail

theorem Conjectures.Cuts.Refutebdaf866b76edfacd4d5d6c80 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let m := n/2
      ∀ a : ℕ, ∃ x : ℕ → ℚ, x 0 = 1 ∧ x m = 0 ∧
        (∀ i < m, x (i+1) ≤ x i ∧ (2*i+1 ∉ C ∨ 2*i+1=a → x (i+1)=x i)) ∧
        (∑ i ∈ Finset.Ico 1 m, ((x i)^3+(1-x i)^3)) +
          (k:ℚ)^2 * (∑ i ∈ Finset.range m, (x i-x (i+1))^3) ≤
            ((m-1:ℕ):ℚ)/4+(k:ℚ)^2) := by
  intro hall
  obtain ⟨x, hx, hy, hs, hc⟩ := hall 503222 (by omega) ⟨251611, rfl⟩ 523
  have hk : Nat.log 2 503222 = 18 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [hk] at hc
  have fixed : ∀ i : ℕ, i < 251611 → (i < 250 ∨ 251361 ≤ i) → x (i+1) = x i := by
    intro i hi he
    apply (hs i hi).2
    left
    intro hm
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hm
    have hp := (Finset.mem_filter.mp hu).2
    have hq := (Finset.mem_filter.mp hv).2
    rcases he with he | he
    · exact exclude (by omega) hp hq
    · apply exclude (t := 503222 - (2*i+1)) (by omega) hq
      rw [Nat.sub_sub_self (by omega)]
      exact hp
  have leftRun := block x (l := 0) (r := 250)
    (fun i _ hi => fixed i (by omega) (Or.inl hi))
  have rightRun := block x (l := 251361) (r := 251611)
    (fun i hl hi => fixed i hi (Or.inr hl))
  have h1 := fullCost x 1 251 (fun i _ hi =>
    Or.inl ((leftRun i (Nat.zero_le i) (by omega)).trans hx))
  have h2 := fullCost x 251361 251611 (fun i hl hi =>
    Or.inr ((rightRun i hl hi.le).trans
      ((rightRun 251611 (by omega) le_rfl).symm.trans hy)))
  have h3 := floorCost x 251 251361
  have h4 : 0 ≤ ∑ i ∈ Finset.range 251611, (x i - x (i+1))^3 := by
    apply Finset.sum_nonneg
    intro i hi
    exact pow_nonneg (sub_nonneg.mpr (hs i (Finset.mem_range.mp hi)).1) _
  change (∑ i ∈ Finset.Ico 1 251611, cost x i) +
    (19:ℚ)^2 * (∑ i ∈ Finset.range 251611, (x i - x (i+1))^3) ≤
      (251610:ℚ)/4 + (19:ℚ)^2 at hc
  rw [← Finset.sum_Ico_consecutive (cost x) (show 1 ≤ 251 by omega)
    (show 251 ≤ 251611 by omega), ← Finset.sum_Ico_consecutive (cost x)
    (show 251 ≤ 251361 by omega) (show 251361 ≤ 251611 by omega), h1, h2] at hc
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at hc h3
  linarith only [hc, h3, h4]
