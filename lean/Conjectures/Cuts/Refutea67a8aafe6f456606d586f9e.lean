import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






namespace FastBitmaskSieve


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


theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def sieve : List ℕ → ℕ
  | [] => 0
  | d :: ds => compRow 524288 d ||| shiftCompRow 524288 1082446 d ||| sieve ds

theorem safe {p : ℕ} (hp : p < 524288) (a : Nat.Prime p) (b : Nat.Prime (1082446-p))
    (ds : List ℕ) (hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 800) :
    (sieve ds).testBit p = false := by
  induction ds with
  | nil => simp [sieve]
  | cons d ds ih =>
    obtain ⟨hl, hu⟩ := hd d (by simp)
    rw [sieve, Nat.testBit_or, Nat.testBit_or, ih (fun e he => hd e (by simp [he]))]
    have h₁ : (compRow 524288 d).testBit p ≠ true :=
      fun h => not_prime_of_testBit_compRow hl h a
    have h₂ : (shiftCompRow 524288 1082446 d).testBit p ≠ true :=
      fun h => not_prime_sub_of_testBit_shiftCompRow hl (by omega) h b
    simp_all

def ball : ℕ → ℕ → ℕ
  | 0, _ => 3
  | j+1, b =>
    let same := ball j b
    let diff := if b = 0 then 0 else ball j (b-1)
    if 174762 / 2^j % 2 = 0 then same ||| (diff <<< (2^(j+1)))
    else diff ||| (same <<< (2^(j+1)))

theorem marked (p : ℕ) (j b : ℕ)
    (h : ((Finset.range j).filter (fun i => 174762 / 2^i % 2 ≠ p / 2^(i+1) % 2)).card ≤ b) :
    (ball j b).testBit (p % 2^(j+1)) = true := by
  induction j generalizing b with
  | zero =>
    change (3 : ℕ).testBit (p % 2) = true
    rcases Nat.mod_two_eq_zero_or_one p with e|e <;> rw [e] <;> rfl
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert] at h
    have hn : j ∉ (Finset.range j).filter (fun i => 174762 / 2^i % 2 ≠ p / 2^(i+1) % 2) := by simp
    rw [ball, Nat.pow_succ 2 (j+1), Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (174762 / 2^j) with hu|hu <;>
      rcases Nat.mod_two_eq_zero_or_one (p / 2^(j+1)) with hp|hp <;>
      simp only [hu, hp, ne_eq, not_true_eq_false, Nat.zero_ne_one, Nat.one_ne_zero,
        not_false_eq_true, ite_true, ite_false, Finset.card_insert_of_notMem hn,
        mul_zero, mul_one, Nat.add_zero, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    · exact Or.inl (ih b h)
    · right
      rw [ite_eq_right (show b ≠ 0 by omega), Nat.testBit_shiftLeft, Nat.add_sub_cancel]
      simp [ih (b-1) (Nat.le_sub_of_add_le h)]
    · left
      rw [ite_eq_right (show b ≠ 0 by omega)]
      exact ih (b-1) (Nat.le_sub_of_add_le h)
    · right
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel]
      simp [ih b h]

def ds : List ℕ := [2,3,5,7,17,13,19,31,11,23,37,67,43,367,167,251,311,563,661,193,29,769,179,359,41]

theorem cert : ball 18 4 &&& sieve ds = ball 18 4 := by rfl

end FastBitmaskSieve

open FastBitmaskSieve

theorem Conjectures.Cuts.Refutea67a8aafe6f456606d586f9e : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∀ u < 2^(k-2), ∃ p ∈ Finset.Ico 5 (N/2),
          Nat.Prime p ∧ Nat.Prime (n-p) ∧
          ((Finset.range (k-2)).filter (fun j => u / 2^j % 2 ≠ p / 2^(j+1) % 2)).card ≤ Nat.log 2 k) := by
  intro h
  obtain ⟨p, hp, a, b, hc⟩ := h 20 (by omega) 1082446 (by change 1048576 ≤ _; omega)
    (by change _ < 2097152; omega) ⟨541223, rfl⟩ 174762 (by change _ < 262144; omega)
  have ht : p < 524288 := (Finset.mem_Ico.mp hp).2
  have hm := marked p 18 4 hc
  rw [Nat.mod_eq_of_lt (show p < 2^(18+1) from ht), ← cert, Nat.testBit_and,
    safe ht a b ds (by decide)] at hm
  simp at hm
