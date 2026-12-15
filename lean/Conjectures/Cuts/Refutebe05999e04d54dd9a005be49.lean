import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat


namespace Gn44Certificate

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


def screen : List ℕ → ℕ
  | [] => 0
  | d :: ds =>
    let rest := screen ds
    if 2 ≤ d ∧ d ≤ 521 then
      (shiftCompRow 2844 (d * 338370 - 338370) d |||
        shiftCompRow 2844 821756 d) ||| rest
    else rest

theorem screen_sound {x : ℕ} (hx : x < 2844)
    (hp : Nat.Prime (338370 + x)) (hq : Nat.Prime (821756 - x)) :
    ∀ ds, (screen ds).testBit x = true → False := by
  intro ds
  induction ds with
  | nil => simp [screen]
  | cons d ds ih =>
    rw [screen]
    split
    · rename_i hd
      simp only [Nat.testBit_or, Bool.or_eq_true]
      rintro ((h | h) | h)
      · have hl := Nat.mul_le_mul_right 338370 hd.1
        have hm := dvd_sub_of_testBit_shiftCompRow hd.1 (by omega) h
        rw [Nat.sub_sub] at hm
        have hdv := (Nat.dvd_sub_iff_right (by omega : 338370 + x ≤ d * 338370)
          (dvd_mul_right d 338370)).mp hm
        exact Nat.not_prime_of_dvd_of_lt hdv hd.1 (by omega) hp
      · have hm := dvd_sub_of_testBit_shiftCompRow hd.1 (by omega) h
        exact Nat.not_prime_of_dvd_of_lt hm hd.1 (by omega) hq
      · exact ih h
    · exact ih

def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 191, 197, 211, 227, 239, 257, 271, 283, 293, 307, 311, 337, 349, 359, 367, 373, 463, 521]

def bit (i : ℕ) : ℕ := 1 <<< i

theorem bit_pow (i : ℕ) : bit i = 2 ^ i := by
  simp [bit, Nat.shiftLeft_eq]

def survivors : ℕ :=
  bit 79 |||
  bit 289 |||
  bit 589 |||
  bit 919 |||
  bit 1003 |||
  bit 1147 |||
  bit 1219 |||
  bit 1267 |||
  bit 1357 |||
  bit 1813 |||
  bit 1927 |||
  bit 1969 |||
  bit 2017 |||
  bit 2083 |||
  bit 2149 |||
  bit 2263 |||
  bit 2449 |||
  bit 2527 |||
  bit 2569 |||
  bit 2809

theorem cover :
    ((screen divisors ||| survivors) &&& (bit 2844 - 1)) = bit 2844 - 1 := by
  rfl

def checkEnd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    if a % b = 0 then (a / b) % 2 == 0 else checkEnd k b (a % b)

theorem checked {x : ℕ} (hx : x < 2844)
    (hp : Nat.Prime (338370 + x)) (hq : Nat.Prime (821756 - x)) :
    checkEnd 16 (821756 - x) (338370 + x) = true := by
  have hc := congrArg (fun y : ℕ => y.testBit x) cover
  have he : (screen divisors).testBit x = false := by
    exact Bool.eq_false_iff.mpr (screen_sound hx hp hq divisors)
  simp only [bit_pow, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    he, hx, decide_true, Bool.and_true, Bool.false_or] at hc
  simp only [survivors, bit_pow, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, or_assoc] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def good (z : ℕ × ℕ) : Prop :=
  z.1 = 0 ∨ z.2 = 0 ∨ ∃ k, checkEnd k z.1 z.2 = true

theorem step {a b : ℕ} (h : good (a,b)) : good (b,a % b) := by
  rcases h with h | h | ⟨k, h⟩
  · exact Or.inr (Or.inl (by change a = 0 at h; simp [h]))
  · exact Or.inl h
  · cases k with
    | zero => contradiction
    | succ k =>
      change checkEnd (k+1) a b = true at h
      rw [checkEnd] at h
      split at h
      · exact Or.inr (Or.inl (by assumption))
      · exact Or.inr (Or.inr ⟨k,h⟩)

theorem stop {a b : ℕ} (h : good (a,b)) (hb : b ≠ 0)
    (hm : a % b = 0) (ho : (a / b) % 2 = 1) : False := by
  rcases h with h | h | ⟨k,h⟩
  · change a = 0 at h
    simp [h] at ho
  · exact hb h
  · cases k with
    | zero => contradiction
    | succ k =>
      change checkEnd (k+1) a b = true at h
      simp [checkEnd, hm, ho] at h

theorem twice {a b : ℕ} (hb : b ≠ 0) (hd : a / b = 2) :
    a = 2 * b + a % b ∧ a % b < b := by
  have he := Nat.div_add_mod a b
  rw [hd, Nat.mul_comm] at he
  exact ⟨he.symm, Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩

theorem initial {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hs : p + q = 1160126)
    (h₀ : p ≠ 0 ∧ q / p = 2)
    (h₁ : q % p ≠ 0 ∧ p / (q % p) = 2)
    (h₂ : p % (q % p) ≠ 0 ∧ (q % p) / (p % (q % p)) = 2) :
    good (q,p) := by
  have ha := twice h₀.1 h₀.2
  have hb := twice h₁.1 h₁.2
  have hc := twice h₂.1 h₂.2
  let x := p - 338370
  have hx : x < 2844 := by omega
  have ep : p = 338370 + x := by omega
  have eq : q = 821756 - x := by omega
  refine Or.inr (Or.inr ⟨16, ?_⟩)
  change checkEnd 16 q p = true
  rw [ep, eq]
  exact checked hx (ep ▸ hp) (eq ▸ hq)

end Gn44Certificate

open Gn44Certificate

theorem Conjectures.Cuts.Refutebe05999e04d54dd9a005be49 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let h := Nat.log 2 k
        ∀ w : ℕ → ℕ, (∀ j < h-1, w j = 1 ∨ w j = 2) →
          ∀ b < 2, ∃ p ∈ Finset.Ico 5 (n/2), ∃ q : ℕ,
            Nat.Prime p ∧ Nat.Prime q ∧ p+q = n ∧
            let X := fun t : ℕ => Nat.rec (motive := fun _ => ℕ × ℕ) (q,p)
              (fun _ x => (x.2,x.1 % x.2)) t
            (∀ j < h-1, (X j).2 ≠ 0 ∧ (X j).1 / (X j).2 = w j) ∧
            ∃ t < n, (X t).2 ≠ 0 ∧ (X (t+1)).2 = 0 ∧ ((X t).1 / (X t).2) % 2 = b) := by
  intro H
  obtain ⟨p, _, q, hp, hq, hs, pref, t, _, hn, hz, ho⟩ :=
    H 20 (by omega) 1160126 (by change 1048576 ≤ 1160126; omega)
      (by change 1160126 < 2097152; omega) ⟨580063, rfl⟩
      (fun _ => 2) (fun _ _ => Or.inr rfl) 1 (by omega)
  let X := fun t : ℕ => Nat.rec (motive := fun _ => ℕ × ℕ) (q,p)
    (fun _ x => (x.2,x.1 % x.2)) t
  have allGood : ∀ i, good (X i) := by
    intro i
    induction i with
    | zero =>
      exact initial hp hq hs (pref 0 (by decide)) (pref 1 (by decide)) (pref 2 (by decide))
    | succ i ih => exact step (a := (X i).1) (b := (X i).2) ih
  exact stop (a := (X t).1) (b := (X t).2) (allGood t) hn hz ho
