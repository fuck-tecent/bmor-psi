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
  (repMask d B) <<< (2 * d)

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
  (repMask d B) <<< (M % d)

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


def marks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => marks f i ||| f i

theorem marked {f : ℕ → ℕ} {i t n : ℕ} (hi : i < n) (h : (f i).testBit t = true) :
    (marks f n).testBit t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · exact Or.inr (e ▸ h)
    · exact Or.inl (ih (by omega))

def tab (d : ℕ) := marks (fun j => marks (fun i =>
  1 <<< (((i^2+j^3) % d)*d+j)) d) d

theorem lookup (d x y : ℕ) (hd : 0 < d) :
    (tab d).testBit (((x^2+y^3) % d)*d+y % d) = true := by
  unfold tab
  apply marked (Nat.mod_lt y hd)
  apply marked (Nat.mod_lt x hd)
  have e : (x^2+y^3) % d = ((x % d)^2+(y % d)^3) % d := by
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  rw [e, Nat.testBit_shiftLeft]
  simp

def copies (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => copies d k + (copies d k <<< (d*2^k))

theorem repeatBit (d w : ℕ) (hw : w < 2^d) (k : ℕ) :
    copies d k * w < 2^(d*2^k) ∧
    ∀ y : ℕ, y < d*2^k → (copies d k * w).testBit y = w.testBit (y % d) := by
  induction k with
  | zero =>
    simp only [copies, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
    exact ⟨hw, fun y hy => by rw [Nat.mod_eq_of_lt hy]⟩
  | succ k ih =>
    rw [copies, Nat.shiftLeft_eq, Nat.mul_comm (copies d k) (2^_), Nat.add_mul, Nat.mul_assoc, Nat.add_comm, Nat.pow_succ 2 k,
        Nat.mul_two, Nat.mul_add, Nat.pow_add]
    constructor
    · have hh := Nat.mul_le_mul_left (2^(d*2^k)) ih.1
      rw [Nat.mul_succ] at hh
      omega
    · intro y hy
      rw [Nat.testBit_two_pow_mul_add _ ih.1]
      split
      · exact ih.2 y (by omega)
      · rw [ih.2 _ (by omega)]
        have e : (y-d*2^k) % d = y % d := by
          calc
            _ = (y-d*2^k+d*2^k) % d := (Nat.add_mul_mod_self_left _ _ _).symm
            _ = _ := by rw [Nat.sub_add_cancel (by omega)]
        rw [e]

def row (d k a : ℕ) := copies d k *
  ((tab d >>> (a % d*d)) % (2^d))

theorem row_ok (d k x y : ℕ) (hd : 0 < d)
    (hb : 6800 ≤ d*2^k) (hy : y < 6800) :
    (row d k (x^2+y^3)).testBit y = true := by
  unfold row
  rw [(repeatBit d _ (Nat.mod_lt _ (Nat.two_pow_pos d)) _).2 y (by omega),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, lookup d x y hd]
  simp [Nat.mod_lt y hd]

def filt (a : ℕ) := ((1 <<< 6800)-2) &&&
  row 64 7 a &&&
  row 63 7 a &&&
  row 55 7 a &&&
  row 13 10 a &&&
  row 17 9 a &&&
  row 19 9 a &&&
  row 23 9 a &&&
  row 29 8 a &&&
  row 31 8 a &&&
  row 37 8 a &&&
  row 41 8 a &&&
  row 43 8 a &&&
  row 47 8 a &&&
  row 53 8 a &&&
  row 59 7 a &&&
  row 61 7 a &&&
  row 67 7 a &&&
  row 71 7 a &&&
  row 73 7 a

def block (v : ℕ) (n : ℕ) := marks (fun i =>
  let p := (v >>> (19*i)) % 524288
  if filt (p*(1106884-p)) = 0 then 1 <<< p else 0) n

def sieve := ((((((((compRow 19 2 ||| shiftCompRow 19 1106884 2) |||
(compRow 18 3 ||| shiftCompRow 18 1106884 3)) |||
((compRow 17 5 ||| shiftCompRow 17 1106884 5) |||
((compRow 17 7 ||| shiftCompRow 17 1106884 7) |||
(compRow 16 11 ||| shiftCompRow 16 1106884 11)))) |||
(((compRow 16 13 ||| shiftCompRow 16 1106884 13) |||
((compRow 15 17 ||| shiftCompRow 15 1106884 17) |||
(compRow 15 19 ||| shiftCompRow 15 1106884 19))) |||
((compRow 15 23 ||| shiftCompRow 15 1106884 23) |||
((compRow 15 29 ||| shiftCompRow 15 1106884 29) |||
(compRow 15 31 ||| shiftCompRow 15 1106884 31))))) |||
((((compRow 14 37 ||| shiftCompRow 14 1106884 37) |||
(compRow 14 41 ||| shiftCompRow 14 1106884 41)) |||
((compRow 14 43 ||| shiftCompRow 14 1106884 43) |||
((compRow 14 47 ||| shiftCompRow 14 1106884 47) |||
(compRow 14 53 ||| shiftCompRow 14 1106884 53)))) |||
(((compRow 14 59 ||| shiftCompRow 14 1106884 59) |||
((compRow 14 61 ||| shiftCompRow 14 1106884 61) |||
(compRow 13 67 ||| shiftCompRow 13 1106884 67))) |||
((compRow 13 71 ||| shiftCompRow 13 1106884 71) |||
((compRow 13 73 ||| shiftCompRow 13 1106884 73) |||
(compRow 13 79 ||| shiftCompRow 13 1106884 79)))))) |||
(((((compRow 13 83 ||| shiftCompRow 13 1106884 83) |||
(compRow 13 89 ||| shiftCompRow 13 1106884 89)) |||
((compRow 13 97 ||| shiftCompRow 13 1106884 97) |||
((compRow 13 101 ||| shiftCompRow 13 1106884 101) |||
(compRow 13 103 ||| shiftCompRow 13 1106884 103)))) |||
(((compRow 13 107 ||| shiftCompRow 13 1106884 107) |||
((compRow 13 109 ||| shiftCompRow 13 1106884 109) |||
(compRow 13 113 ||| shiftCompRow 13 1106884 113))) |||
((compRow 13 127 ||| shiftCompRow 13 1106884 127) |||
((compRow 12 131 ||| shiftCompRow 12 1106884 131) |||
(compRow 12 137 ||| shiftCompRow 12 1106884 137))))) |||
((((compRow 12 139 ||| shiftCompRow 12 1106884 139) |||
(compRow 12 149 ||| shiftCompRow 12 1106884 149)) |||
((compRow 12 151 ||| shiftCompRow 12 1106884 151) |||
((compRow 12 157 ||| shiftCompRow 12 1106884 157) |||
(compRow 12 163 ||| shiftCompRow 12 1106884 163)))) |||
(((compRow 12 167 ||| shiftCompRow 12 1106884 167) |||
((compRow 12 173 ||| shiftCompRow 12 1106884 173) |||
(compRow 12 179 ||| shiftCompRow 12 1106884 179))) |||
((compRow 12 181 ||| shiftCompRow 12 1106884 181) |||
((compRow 12 191 ||| shiftCompRow 12 1106884 191) |||
(compRow 12 193 ||| shiftCompRow 12 1106884 193))))))) |||
((((((compRow 12 197 ||| shiftCompRow 12 1106884 197) |||
(compRow 12 199 ||| shiftCompRow 12 1106884 199)) |||
((compRow 12 211 ||| shiftCompRow 12 1106884 211) |||
((compRow 12 223 ||| shiftCompRow 12 1106884 223) |||
(compRow 12 227 ||| shiftCompRow 12 1106884 227)))) |||
(((compRow 12 229 ||| shiftCompRow 12 1106884 229) |||
((compRow 12 233 ||| shiftCompRow 12 1106884 233) |||
(compRow 12 239 ||| shiftCompRow 12 1106884 239))) |||
((compRow 12 241 ||| shiftCompRow 12 1106884 241) |||
((compRow 12 251 ||| shiftCompRow 12 1106884 251) |||
(compRow 11 257 ||| shiftCompRow 11 1106884 257))))) |||
((((compRow 11 263 ||| shiftCompRow 11 1106884 263) |||
(compRow 11 269 ||| shiftCompRow 11 1106884 269)) |||
((compRow 11 271 ||| shiftCompRow 11 1106884 271) |||
((compRow 11 277 ||| shiftCompRow 11 1106884 277) |||
(compRow 11 281 ||| shiftCompRow 11 1106884 281)))) |||
(((compRow 11 283 ||| shiftCompRow 11 1106884 283) |||
((compRow 11 293 ||| shiftCompRow 11 1106884 293) |||
(compRow 11 307 ||| shiftCompRow 11 1106884 307))) |||
((compRow 11 311 ||| shiftCompRow 11 1106884 311) |||
((compRow 11 313 ||| shiftCompRow 11 1106884 313) |||
(compRow 11 317 ||| shiftCompRow 11 1106884 317)))))) |||
(((((compRow 11 331 ||| shiftCompRow 11 1106884 331) |||
(compRow 11 337 ||| shiftCompRow 11 1106884 337)) |||
((compRow 11 347 ||| shiftCompRow 11 1106884 347) |||
((compRow 11 349 ||| shiftCompRow 11 1106884 349) |||
(compRow 11 353 ||| shiftCompRow 11 1106884 353)))) |||
(((compRow 11 359 ||| shiftCompRow 11 1106884 359) |||
((compRow 11 367 ||| shiftCompRow 11 1106884 367) |||
(compRow 11 373 ||| shiftCompRow 11 1106884 373))) |||
((compRow 11 379 ||| shiftCompRow 11 1106884 379) |||
((compRow 11 383 ||| shiftCompRow 11 1106884 383) |||
(compRow 11 389 ||| shiftCompRow 11 1106884 389))))) |||
((((compRow 11 397 ||| shiftCompRow 11 1106884 397) |||
(compRow 11 401 ||| shiftCompRow 11 1106884 401)) |||
((compRow 11 409 ||| shiftCompRow 11 1106884 409) |||
((compRow 11 419 ||| shiftCompRow 11 1106884 419) |||
(compRow 11 421 ||| shiftCompRow 11 1106884 421)))) |||
(((compRow 11 431 ||| shiftCompRow 11 1106884 431) |||
((compRow 11 433 ||| shiftCompRow 11 1106884 433) |||
(compRow 11 439 ||| shiftCompRow 11 1106884 439))) |||
((compRow 11 443 ||| shiftCompRow 11 1106884 443) |||
((compRow 11 449 ||| shiftCompRow 11 1106884 449) |||
(compRow 11 457 ||| shiftCompRow 11 1106884 457)))))))) |||
(((((((compRow 11 461 ||| shiftCompRow 11 1106884 461) |||
(compRow 11 463 ||| shiftCompRow 11 1106884 463)) |||
((compRow 11 467 ||| shiftCompRow 11 1106884 467) |||
((compRow 11 479 ||| shiftCompRow 11 1106884 479) |||
(compRow 11 487 ||| shiftCompRow 11 1106884 487)))) |||
(((compRow 11 491 ||| shiftCompRow 11 1106884 491) |||
((compRow 11 499 ||| shiftCompRow 11 1106884 499) |||
(compRow 11 503 ||| shiftCompRow 11 1106884 503))) |||
((compRow 11 509 ||| shiftCompRow 11 1106884 509) |||
((compRow 10 521 ||| shiftCompRow 10 1106884 521) |||
(compRow 10 523 ||| shiftCompRow 10 1106884 523))))) |||
((((compRow 10 541 ||| shiftCompRow 10 1106884 541) |||
(compRow 10 547 ||| shiftCompRow 10 1106884 547)) |||
((compRow 10 557 ||| shiftCompRow 10 1106884 557) |||
((compRow 10 563 ||| shiftCompRow 10 1106884 563) |||
(compRow 10 569 ||| shiftCompRow 10 1106884 569)))) |||
(((compRow 10 571 ||| shiftCompRow 10 1106884 571) |||
((compRow 10 577 ||| shiftCompRow 10 1106884 577) |||
(compRow 10 587 ||| shiftCompRow 10 1106884 587))) |||
((compRow 10 593 ||| shiftCompRow 10 1106884 593) |||
((compRow 10 599 ||| shiftCompRow 10 1106884 599) |||
(compRow 10 601 ||| shiftCompRow 10 1106884 601)))))) |||
(((((compRow 10 607 ||| shiftCompRow 10 1106884 607) |||
(compRow 10 613 ||| shiftCompRow 10 1106884 613)) |||
((compRow 10 617 ||| shiftCompRow 10 1106884 617) |||
((compRow 10 619 ||| shiftCompRow 10 1106884 619) |||
(compRow 10 631 ||| shiftCompRow 10 1106884 631)))) |||
(((compRow 10 641 ||| shiftCompRow 10 1106884 641) |||
((compRow 10 643 ||| shiftCompRow 10 1106884 643) |||
(compRow 10 647 ||| shiftCompRow 10 1106884 647))) |||
((compRow 10 653 ||| shiftCompRow 10 1106884 653) |||
((compRow 10 659 ||| shiftCompRow 10 1106884 659) |||
(compRow 10 661 ||| shiftCompRow 10 1106884 661))))) |||
((((compRow 10 673 ||| shiftCompRow 10 1106884 673) |||
(compRow 10 677 ||| shiftCompRow 10 1106884 677)) |||
((compRow 10 683 ||| shiftCompRow 10 1106884 683) |||
((compRow 10 691 ||| shiftCompRow 10 1106884 691) |||
(compRow 10 701 ||| shiftCompRow 10 1106884 701)))) |||
(((compRow 10 709 ||| shiftCompRow 10 1106884 709) |||
((compRow 10 719 ||| shiftCompRow 10 1106884 719) |||
(compRow 10 727 ||| shiftCompRow 10 1106884 727))) |||
((compRow 10 733 ||| shiftCompRow 10 1106884 733) |||
((compRow 10 739 ||| shiftCompRow 10 1106884 739) |||
(compRow 10 743 ||| shiftCompRow 10 1106884 743))))))) |||
((((((compRow 10 751 ||| shiftCompRow 10 1106884 751) |||
(compRow 10 757 ||| shiftCompRow 10 1106884 757)) |||
((compRow 10 761 ||| shiftCompRow 10 1106884 761) |||
((compRow 10 769 ||| shiftCompRow 10 1106884 769) |||
(compRow 10 773 ||| shiftCompRow 10 1106884 773)))) |||
(((compRow 10 787 ||| shiftCompRow 10 1106884 787) |||
((compRow 10 797 ||| shiftCompRow 10 1106884 797) |||
(compRow 10 809 ||| shiftCompRow 10 1106884 809))) |||
((compRow 10 811 ||| shiftCompRow 10 1106884 811) |||
((compRow 10 821 ||| shiftCompRow 10 1106884 821) |||
(compRow 10 823 ||| shiftCompRow 10 1106884 823))))) |||
((((compRow 10 827 ||| shiftCompRow 10 1106884 827) |||
(compRow 10 829 ||| shiftCompRow 10 1106884 829)) |||
((compRow 10 839 ||| shiftCompRow 10 1106884 839) |||
((compRow 10 853 ||| shiftCompRow 10 1106884 853) |||
(compRow 10 857 ||| shiftCompRow 10 1106884 857)))) |||
(((compRow 10 859 ||| shiftCompRow 10 1106884 859) |||
((compRow 10 863 ||| shiftCompRow 10 1106884 863) |||
(compRow 10 877 ||| shiftCompRow 10 1106884 877))) |||
((compRow 10 881 ||| shiftCompRow 10 1106884 881) |||
((compRow 10 883 ||| shiftCompRow 10 1106884 883) |||
(compRow 10 887 ||| shiftCompRow 10 1106884 887)))))) |||
(((((compRow 10 907 ||| shiftCompRow 10 1106884 907) |||
(compRow 10 911 ||| shiftCompRow 10 1106884 911)) |||
((compRow 10 919 ||| shiftCompRow 10 1106884 919) |||
((compRow 10 929 ||| shiftCompRow 10 1106884 929) |||
(compRow 10 937 ||| shiftCompRow 10 1106884 937)))) |||
(((compRow 10 941 ||| shiftCompRow 10 1106884 941) |||
((compRow 10 947 ||| shiftCompRow 10 1106884 947) |||
(compRow 10 953 ||| shiftCompRow 10 1106884 953))) |||
((compRow 10 967 ||| shiftCompRow 10 1106884 967) |||
((compRow 10 971 ||| shiftCompRow 10 1106884 971) |||
(compRow 10 977 ||| shiftCompRow 10 1106884 977))))) |||
((((compRow 10 983 ||| shiftCompRow 10 1106884 983) |||
((compRow 10 991 ||| shiftCompRow 10 1106884 991) |||
(compRow 10 997 ||| shiftCompRow 10 1106884 997))) |||
((compRow 10 1009 ||| shiftCompRow 10 1106884 1009) |||
((compRow 10 1013 ||| shiftCompRow 10 1106884 1013) |||
(compRow 10 1019 ||| shiftCompRow 10 1106884 1019)))) |||
(((compRow 10 1021 ||| shiftCompRow 10 1106884 1021) |||
((compRow 9 1031 ||| shiftCompRow 9 1106884 1031) |||
(compRow 9 1033 ||| shiftCompRow 9 1106884 1033))) |||
((compRow 9 1039 ||| shiftCompRow 9 1106884 1039) |||
((compRow 9 1049 ||| shiftCompRow 9 1106884 1049) |||
(compRow 9 1051 ||| shiftCompRow 9 1106884 1051)))))))))

def checked := ((((((block 0x269e04c34093e81271024be0479c08e1811690228a043c4081e8101f01f4203d34076a80e7501cae033ec065980bc3016ae02d44058d80ad9014ce0287c04f1809590125e0229404348085d0104e0203c038f806b900d060193402e78059300a2a013f40263804a9008920109401e5803ad006ee00c74015580281004d20082400fb801cd002c20041c0080800c500112001c400298002f 64 |||
block 0x54ca0a364146082897050ce0a16c141e8280d04fc609f4413e28276b04ea6099a413258260f04ae6094f4127a8249b048fa090a411ea822f70454608a7411338224f043ea087a410eb82195042fa0857c103181fd303f3a07e440f5681e1703af60746c0deb81b830359206ac40d4381a69034a2066d40cd18183b02faa05e940bcf816b502cda0560c0ab281529029ce052c409ec81367 64) |||
(block 0x827e1048420308402b07e760fbfc1f4383e8107c1e0f8241ebc83d19078e20f0d41da283b03075ca0e7ec1ccd83929072460e15c1c258377f06e920dc041b74836d106d5a0d94c1b1a835b706b320d4241a7883491068aa0d0dc1a0983401067420cd7c1976832b70651a0c97418b3830b905ff20bf6c17e182f0905da60ba5c171282d7105a9a0b36c164f82c810579a0ae8c15aa82ab9 64 |||
block 0xb37a166c42ccf859990b2ea164842c6f858c70b0da160ac2bf7857d10af4215ddc2b7f856e70ac96158cc2afe855790aa1a150d42975852e50a4321484c286a850c90a12613f6427b384f4909c6a1385c26fc84d51098fe12fa4258584a81094061279424ef849730917211fb423d28470f08da611a74231e845e308b5a113e42225843eb0876a10ea421a784337084fa108bc20f384193 64)) |||
((block 0xe7be1ce1439b08735b0e4761c85c38e1871870e2ba1bf8c37b286e330dbee1b70436bf86d2b0da4a1b434366586c9b0d91e1b16435c386b270d3c61a62434a38692f0d2521a2c4342b868090cf9a19e14338c8667d0cc76197fc32ab865390c9ee1928c31f4863b30c5fe18b5431528629f0c4961889c3110861c70c3221808c2fea85ed90bd16178ac2f0985db90b9f21703c2d08859db 64 |||
block 0x117fa22fdc45d488af5115ae22acc44c0889451124e224244469887dd10f4221c5c4367886b710c7e21434424a88483108ca20f9c41b4883331063620bf4416f88261104862087c40528804b100422000c3fe687f790fdf61fa9c3f4d87e2f0fb6e1f4cc3e5187c310f80e1efa43dcd87b3b0f53e1e92c3cec879cd0f17e1e2843c1a877f90ef9e1dc0c3ad0875770e9561d2343a168741b 64) |||
(block 0x148ae2908451f28a3c7146e628a5450d28a18d141e227ecc4fca89f2f13b52274c44e7189cbf138ca2708c4e0889b931371a2684c4cca898c31310e260544bbf8972512df625a844b328962f12bf2256044a9389521128da2513c49ee8933b124ae2476448e0891bb1230a24584486288fd511f6e23da447a288f2d11d5e239e4473988e1f11bea2369c469188d0b11956231ec463788c39 64 |||
block 0x1826e303bc604d8c07d180ca2ff3c5fc38bed917cfe2f96c5e6a8bc5d178062ee5c5dad8bb3d1757e2e79c5c9c8b9151710a2df2c5b4f8b5bb16b5e2d5e45a0b8b345166062cb1c59098b1b3161da2c2c4580a8affd15f762bba457478ae5915c9a2b2a4561b8abc5155562a77c54e08a9a3152862a41c546b8a85f1503a2a01453d58a72d14e1e29aec53488a5e914b4e2924c523a8a463 64))) |||
(((block 0x1bda237a846f2c8de291bc16375bc6e428db6b1b57a366d46c6b8d8bf1b046360446b9f8d7211abea355dc6a918d44b1a8663509c69a18d2fb1a5c634a0c691a8d1bd1a2ae3413c68098cfb319f363359c66a48cd1f199123313465e18ca73192fa325ac64a08c905191aa322dc64468c85718e0e3188c62a88c5091897631244622a8c4011877e30e0c61b28c3471859e308fc60e68c173 64 |||
block 0x1fd3e3f9ec7f018fd851fa323f4347e7d8fc651f8523eec47d968fa971f23a3e2dc7c168f7791ed363d82c7adb8f58d1ea063d28c7a428f4251e6b23c89c78d78f0cb1e06a3c0bc77608ee731dbae3b39c75b08eaad1d4e23a8bc74b48e8af1d1523a06474008e7d71cf8a39cbc735b8e6ab1ccea398fc73108e5851c8a638ffc71e48e39f1c37e385c470798e0451c00637e146fb98ded7 64) |||
(block 0x2403a47e348fb191f4b23db247b348ed691d8323aa64700c8dfe91bc72366e46cc48d2f919a5232de463f48c3f918612301a45cbc8b799154f224fe4493c88b8911352210243fdc87da90f6121d8a43a24872990e1721b26434fc860c90b952154a429d484fb90967212b6424ac8456907f920eba41a448318905f520a5e4139c824690259204764085c80e4901332016a3fe3c7f798febd 64 |||
block 0x27bb64f2d49dc793b2f276224ebcc9d4093a57273d64e53c9c599387d270ca4e17c9c23937c926f1a4da149b12935e926b124d5349a8e934c32696e4cf4c999e9317b262724c364979a92ee725d4a4b9a4971392deb25ba64b6d496b092d19259964a4ec93fb927df24f0a49d849383926ad24d1e49a2493389265924c764967c924b9236524616489d490ec921432413648254903b9205f 64)) |||
((block 0x2af5255db4ab23956232ab62552d4aa15953e32a78a54d34a97f952f32a40654734a8da950b929fce53ce4a79094ea329cc253834a6d994d41299ce5318ca5f894b19295ba5285ca4cc9484f28fa251efca3c19474128e0a51b3ca3529460f28bbe51764a28f94477286f650da4a1ae9428b2847a5087ca10c941c5283725060ca0799406f280ba500849fb693f4927d964fa3c9f3e93df9 64 |||
block 0x2e6de5c9e4b91e970ff2e1b65c354b81696fc72df525bafcb6bd96cdf2d98e5b184b62496b412d62e5a944b519969d32d32e5a32cb429967f92cf2659d74b393966c12cd5e59a8cb336965292c9ce5924cb21c963612c6b658c94b1689626b2c42e5867cb04b9605b2bff657dacaf4c95e392bbee57764aed495d9d2b95a57254adf095bab2b5b25696cad2a959e32b31e563b4ac5895893 64) |||
(block 0x3191262f54c5c998b573167e62b1cc55d98a31313de625f4c461988ab3114a62234c413987af30e0e616dcc254984493074260ddcc1b29833b3061660b3cc15898293304de608ccc0a19813d3020260044bffc97eb52fd525f8dcbefd97d2f2f9e65f39cbe3a97c032f7b25ee14bda797a7d2f4a65e52cbc87978cd2ef4e5de24bb79976932ec8a5d80cbaf2975a32eae65d44cba68973ed 64 |||
block 0x352f66a574d3eb9a7ad34efa69cecd3649a6ab34c12697dcd2cb9a3f33477a68c24d1609a20d341fe67fdccfdd99f4333dd267b2ccf5999e8933bf267784ce9099c5b338aa6707ccdee99b2f332c26641ccc7a9985f330b265f84cbde9972732d2e65984cb2a9963d32c6e6587ccab5994db329326506cc9fe9929b32506648a4c8699900731f5a63d64c79a98f1131c42635b4c6ad98d31 64)))) |||
((((block 0x3891a7118ce2289c42d386e670a3ce1449c1cf3837a705ece0a29c139381fa70244e0369c0553806e6fee4df919bec337cd26f7c4ded19bd7937a026f1c4dd969bb093759a6eabcdcd39b9653720a6e0ccdc019b7c136b866d67cdab49b515369b26d25cda0c9b3fb367ba6ce84d9c49b2d53629e6c1dcd7f69af8d35de26ba74d69d9ad1735a226b384d64c9abe5357166ac4cd5269aa11 64 |||
block 0x3bd8277a14ef369de673bc327784ceee89dda13bb36771bcee289dbbb3b74676c7ced839dae93b5a276934ecf09d9c33b36e76574ec5a9d8af3b0e675e84ebb29d75f3adce75a64eb2e9d5673a9de752b4ea389d4173a7ce74da4e9a89d3273a402747ece8979d0f93a17a74204e83a9cf2b39cca7391ce7029cb3b395fe72b0ce4b69c93d3918a7229ce4059c71b38d4671a74e2e89c4db 64) |||
(block 0x4085280f3d01aba022b403d2806b50091a00e74011a7f91cfe609fb653f5927e9a4fcfe9f9f73f21a7dffcfbed9f7693ee7e7dcb4facd9f5893ea227d3b4fa649f46f3e8427d054f9929f2713e46a7c7e4f8d59f16f3e2c67be24f70d9edfd3d9ba7b02cf5f39ebe13d61e7aad4f54e9ea433d4027a534f4979e9113cf2e79db4f3809e67d3ca2a790c4f2039e3ad3c6a6783a4f0059dff3 64 |||
block 0x441ca8837d1060a202543efa87dc50f55a1e6f43c8a8765d0ebca1d43439ba8711d0da2a1a9143456865050c91a1905431da862ad0bcea177f42e1a85a250b17a150f429a68506509f1a13834259e848fd0919a11df423528452507eda0fbd41e4e83b4d075aa0e614196e82b750559a0a6541482827fd046ca08854104a81fbd03f4a06f340d328198d0307a060340a26813ed0244a044d 64)) |||
((block 0x48cee918a522e1a451b489e29134d2212a43b34871290dad2116a40bf481429017d1f45a3e4347aee8f1bd1df8a3b79476e68ea0d1d32a38eb471828e13d1c0ca378346e528da4d1b46a368746c5a8d0751a0ba33d5467868cd2d1936a315f461aa8c06d17a4a2dc345b1a8b425162aa2b8f456228abb51549a2a5d4538e8a62d144aa27cf44e6689bc512bba25534494a8912d11d7a22d7 64 |||
block 0x4c62a98b0530f1a61a74c1e6983553043a60814c0969803d2f7da5ebf4bd4e977252eb7a5d3f4ba069728d2e36a5bcb4b6ee967652ce6a59914b2b6965552c8fa58294b02e9602d2beda56314aa82952c52a46a54694a82a94d9d29a4a52954a3b69467d2893a50794a0e6940dd27cda4f2f49cea938cd26b6a4d6149a62934ad2659a4c53497c292e1d2521a4a254943291cc5235fa46a1 64) |||
(block 0x504bea082d4102a81c35030ea0365401ea801f5001aa00053ff1a7ebd4fd329f4dd3e4da7c654f8829ecfd3cfaa79d74f1b69e2053be6a77374ee0e9db8d3b56a76834eca69d7553a84a74e54e7de9cca53946a72754e3b29c47d3838a6fd54de1e9bbc53700a6d2f4d8f69ae7535c2a6b7f4d6ce9acad3547a6a5f4d12299c45337ca665d4cc8a99885330da64d74c8469901531b4a634b 64 |||
block 0x5447ea889d50feaa18553ffea7f854fc9a9f6953eaea7a5d4f3ca9de353a3aa73fd4e70a9c9f5381ea69ad4cf9a99cf532f6a655d4c3fa984952faea5d654b82a965152b3aa55854aada95015285ea4ef549c9a92e5524aaa48ad48cda916551f82a3ab54738a8e2f51c22a35754684a8ccd5178aa2bcd456aa890d5120ea223d443ea87e150de2a1a754321a85bf50a52a0e8d4189a82a1 64))) |||
(((block 0x5847ab089560fdac1dd5826ab03e5603dac05d57f52afc355f2fabe5957c0aaf7b55ee1abcfd57982af25d5e3fabc0d576d6aed355cdaab98b5708eae0bd5bd5ab79356ea2ada155b27ab60d56baead4ed5a73ab4ab568d2ad03d598cab2a75648eac7555890ab0cd55f2aaba355725aad67557feaad155557aaa3d5537eaa60d54b5aa94d55216aa235540aaa76d5492ea91e5520faa353 64 |||
block 0x5c24eb83356fc7adef35bbbeb74356e77adc9b5b88eb6fb56d9cadb2d5b5eeb6b056d5dada435b312b62dd6b44ad55d5aaa2b54cd6a5dad4855a7aeb4c8d6973ad2a55a1d2b431567e7acfb159dbeb374566d0acd9b59b06b33256658acc575982ab2e5d6577acac559512b26dd64cfac94b59242b22d5641eac7e358f72b1df563afac72958c36b180d62ecac5a35892ab11c5620eac345 64) |||
(block 0x603fac04ad807aaffab5fda6bf9857e4cafc095f7fabef1d7d41afa595f3dabe79d7ce7af9a55f2eabe2757bd3af6275eb2ebd53d7a9baf3b75e756bcb7d7918af2075e3a2bc3fd7816aef975de86bba8576cfaed575d99abb0ad75ebaeb415d472ba59d74adae92b5d196ba0ed73b4ae75d5ce7eb9b957348ae6195cb72b951d7297ae4995c6feb8d0d7138ae21d5c40ab876d70d5ae151 64 |||
block 0x641e6c824d902bb1ffd63e9ec79658ec0b1d4b63922c71e58db5b1a396338ec66bd8c98b184162f56c59e58ae5b154d629c2c51158908b118d62236c427587c7b0f4161beec37c586f5b0db561a86c34658656b0c836188ec30a585fcb0b9f6167ec2c858575b0a4f61432c283584f7b093b61156c20b583b3b070d60d12c19c5830eb054560a06c13358227b03dd6077ec0a65810db0203 64)) |||
((block 0x67feacfe259f55b3de56774acec3d9d5db3a73673c6ce5c59ca3b3911671f2ce2659c3ab375566e92cd9f59b11b360566b56cd64d9a60b34b566886ccb55994fb32216639acc6bd989eb306565f26cbc85977bb2ec165c9ecb9259703b2d9565abecb3e595ecb2ae965596caa2594aeb295765122c9ced9382b25d364acec94ad9280b24c56491ec916591fcb2279644e6c85359097b2129 64 |||
block 0x6c36ad838db026b5ff36bf4ad7badaf66b5ea96bc62d7715ae82b5ce76b9aad7235ae1cb5b436b61ad6c1dad29b5a3b6b15ed61cdabc4b57536adf2d598dab1cb56036aaaad4ffda996b51ad6a14ad4115a7b9b4e4d69c8ed379da636b4bd7696eed2dc5a555b4a15693a6d2585a480b48656905ed1c0da333b45bf68b66d106da1fbb437968692d0c7da174b42776843ad0485a069b3ffb 64) |||
(block 0x7019ee01bdbfd1b7f676fc2edf605bebdb7cf16f7aedee25bdb5b790d6f196de23dbbf3b77c36ef3eddda5bb3fb76016ea9add4a5ba7cb74f36e93edd175ba04b73a96e6aadcb75b968b72b96e296dc3ddb821b70076df8adba65b740b6e2d6db8edb5e5b653b6c236d816dac85b527b69d16d366da655b4acb69056d10ed9fc5b3d7b677f6ce3ed98d5b2fcb64fd6c916d919db22ab621b 64 |||
(block 0x74d16e99fdd2f4ba5b37497ae921dd228ba3d37467ae8b8dd126ba1b17401ae7fedcf73b9e5173966e6ef5cddbb9b63734f2e693dccdfb997d72dd2e558dca7bb949d727d2e4efdc9a9b934d725aae4255c83bb900571f9ee3e35c799b8e9d71c7ae363dc64fb8c2771812e2bedc48ab887f70efae1765c2e6b859770a4ae1315c21ab83f37073ee0e4dc1c0b82eb70462e0745c0bbb8147 64 |||
block 0x792e2f23fde479bc82d7904ef1cdde34dbc65f789eef12ede218bc2ff784c6f05cde065bbff977eaeef925dedfbbd5f7799eef0cdddefbbb4977566ee965dd26bb9bd7718eedd05dacebb4b9768eeed0edd9fcbb3c9765b2ec955d921bb1e37626aec42dd86dbb09f76102ec1d5d801baeef75bceeb6add6c6bad75759e2eb275d61ebaaf3753caea6a5d4aaba90175112ea17dd3a8ba739 64)))))) |||
(((((block 0x7d1a6fa07df3b5be7177cdc2f9a95f340be6637cc1ef96d5f289be46b7c8bef9135f208be3cf7c732f8cfdf18abe2497c3def8415f025be0337bf3af7cddef50bde297baf6f74fdee1bbdc2b7b6b2f6ca5ed3abd70f7ad5ef596deb0cbd5417aa46f52ddea4cbd3d97a6fef4d3de989bd2d77a1b2f42ede85abd0af7a002f3b6de6f2bcddf79a6ef32e5e64dbcc957988ef2f3de5c9bca25 64 |||
block 0x8178b02e0e0558c0a27811eb0228603e4c07b180f2701e1e037ec06f780ae301566027fc04f3809b70103e0171c022980177001b60003bffef7ffd2ffd4dff7cbfe8d7fb9aff3a5fe17bfa8b7f4e6fe8adfcdfbf9837eefefdd0dfb80bf6c57ed2afd9adfadebf4cd7e916fd155f9dcbf3a77e6cafcd1df919bf2037e3b2fc4c5f886bf0b97de5afba5df6eebed477da22fb1d5f5e3be939 64) |||
(block 0x85ebf0bbce1764c2e3385c2b0b68e1638c2abb8531309ff613b3c25ab849a70919e11d6c2389846d708cee116dc22c3844d30879610b6c21018408f07f9e0f99c1c4b8384f06b160d14c195d831cb063360bfdc17ef82fbb05d960b3ac163982c2b056760a9ec15258294f052560a44c13e18255f04aa60918c11bf82163042ae07c2c0ee981d1f038ee071ac0d8781a2b0334e060fc0be9 64 |||
block 0x899db132de2658c4bbb8961b12b2e255cc49e7892a3121862412c46d588cf71170622d4c4405885471099e2103c41c58823b103861ff2c3ebf87c8f0f88e1ee4c3d7b87a370f2ee1dd9c3bad876fb0ebfe1d55c3aa5874a30e83e1cdac39618723f0e38e1c26c37db86f630de4e1bb1c374586dbf0d9ce1b15c3565867fb0cfde19efc3301865a30c8ee190ec30eb860ab0c06617bec2f65 64)) |||
((block 0x8e02b1bd863771c6e898dabb1b3ae365ac6caf8d9231b13e35e2c6bb98d68f1a59e33c6c64b18c8f7190e63213c62a18c4b3188ee3102c61518c1fb1807e3000c5fe98bf2b17d662fa6c5ef98ba3f174662e41c5c238b64316b062d30c5a258b3731657e2c19c57eb8af5f15e462b9ec56298ab7b1558e29e8c53778a68f14c2e2916c521b8a3b3145fe2892c4f2789e1f1387e26a6c4d0b 64 |||
block 0x923f3247b648eac91819209f23efe4755c8d2b91a0f230be45d2c8b699168b22bae4569c8aa99152f22686444cc887b9102b21dfe437ac863b90bf321456420cc84079074f20cbe40b6c814f90227200a64005c7fed8ffcf1fe4e3ef7c7d6b8fa2f1ef963daac7b318f6031ea0e3d35c7a418f31b1e55e3c9cc78df8f13b1dfa63ba0c76a58eb771d6463a47c739f8e3731c5de3858c70ab 64) |||
(block 0x959572b15e5607caba3956cf2ad6e5568ca9459521f2a1ce542dca7c594e5329b3e5346ca67b94ceb299be52fbca5a9949eb292b6522fca459948472905e51edca2d3944c32887e50dfca18394217282f65013c9f4993d07279664ef3c9db193a97273064e15c9ba7936ef26d364d25c99af9332f264c64c3ec98479302325d764b9cc973392c9f258c64ac7c939d9263f24bee4950c9253 64 |||
block 0x9970732b3e6549cca87991df3207663f9cc77b98e9731cfe6393cc6c798b8b3169e62b2cc45d988af311466210cc29b983ff306066084cc00797f8b2fd4e5f3acbe6397b9b2f4c65e89cbcef979432f1f65e14cba5b973a32e6b65c22cb82d970072ded65bc8cb6d796d7f2d9365adbcb58d96a2b2d31e5937cb215962ff2c5e658a1cb0a195ef72bd5e5766cae8b95bbb2b5965682cace7 64))) |||
(((block 0x9e40b3c4fe77f7cef8f9dd573ba1e770acecdd9d8173ae0675b1ce93b9cecf39c7e72b1ce4af9c80338f767128ce19d9c293381de701dcdf6f9bd3b37a5e6f2acde199bb7f3733e6e5ecdb8b9b6e736d266d8ccda239b40b3655e6c6fcd7e39af4f35e3e6b79cd5eb9a7e734e3669b7cd2a39a3eb347a668cdcd0c99a103340b667bcccecb99c9b338d666ccccd03999bf332466624ccc37 64 |||
block 0xa262f44a068934d1131a208343eae8781d0e67a1c27435de8682d0c0fa177742cf6855fd0aada13f34264e849fd0891a0feb41fbe83dfd0675a0c674186e82fbd05f1a0b474150e8229d0411a077b40c86815ad0297a0517406e680b2d00c99ff0b3fbbe7f47cfe5f9fac73f3de7e12cfbc59f7433ee267c7acf8299f0473de367bb7cf62b9eb133d21e7a04cf3eb9e72f3ce4679c5cf241 64) |||
(block 0xa604f4b91e96ead2cc1a58ff4afbe95acd2b1da55ff4a98e94fbd2991a526f4a4969438d286ba4fdb49e0692fad25bfa4a8f491d69207d23f7a47b348eee91c2d2379a45a3488d690b1d215da421f483c69054d2055a3dcf479768f19d1e15a3b3b472b68de4d1bc3a353b464be8c67d1821a2ffb45fae8befd17a9a2d7345ace8b23d160ba2b57455a68a99d14bba292f452168a12d13a7 64 |||
block 0xa985f52edea5d5d4b7ba96a352bf6a530d4905a91b752296a3ddd479da8e8751c7ea38cd4683a8cd751996a2ded4545a873750df6a1acd41a3a820f50406a056d40a7a7e134fabe9f36d3db9a7abf4f15e9e10d3c15a77774ed3e9d98d3b13a731b4e3c69c2ad381fa6fd34dac69b2ed35fda6b8f4d6be9a9bd3441a68474cf0e99d8d3339a66674cc56995ad3267a635b4c27e984cd3069 64)) |||
((block 0xad31b5a5d6b48ad68e5ad0c35a10eb3e8d66e7acdc35998eb2cbd655bac9f759376b1ead637bac67358926b118d6195ac2b3583feb067d60a5ac05b57ed6afc2d5f49abe0f579aeaf1dd5e35aba7f57426ae54d5c37ab83356cbead82d5a3fab38356586ac47d579faae6755b66aae2d5571aa9b755356aa49d53cdaa78354726a8b7d511baa21f5428ea7b8d4e7ba9c8b53796a6e3d4d79 64 |||
block 0xb1b1b633f6c678d8c5bb18576307ec5d6d8aa5b144f6271ec4c8d8931b111361e36c360d866db0c87617d6c2f7d85d7b0b1f61296c234d8445b05f7607e6c0c9d80cdaffaf5fe0ebfafd7e87afc5b5f226be1dd7c35af73f5ee06bd81d7af1af5d75e84ebcfdd7989af2175e356bc64d788daee4b5d34eba1bd7095adf275bd2eb77ed6e7fad9ab5b2f6b610d6b79ad5af5aa9eb54dd69e7 64) |||
(block 0xb5f076bbe6d776daebdb5b8f6b3bed66bdab75b55fb6ab66d4e8da8b7b50d369c4ed362da611b4b576964ed2c6da51bb472b68b26d146da22db43e3685fed09eda0e9b4143678aecf06d9d95b39db6733ece52d9c69b377766c7eccfcd9969b32bb66516cc3cd97a1b2efb65b56cb2ed9657b2adb652cec9f0d939fb26c764baec948d918fb226b6424ec831d903fb207363a6ec72fd8da5 64 |||
block 0xba3837468ee8b3dd125ba12b73da6e712dcdcbb983772d3ee559dca95b945372816e4e7dc9abb91bf721fee35bdc687b8cc77189ee28cdc4d7b89737126ee235dc3f3b86df70d46e154dc27fb8457707bee0e8dc153b82777048edfecdbf37b7d1f6f4fede57dbca3b777f6ed1edcf8db9c1b73476e1dedc0bdb7ffb6f3f6d93edab5db3fdb66636c70ed8c3db163b61236c0f6d7f1dafc5 64)))) |||
((((block 0xbe37f7c6e6f876df0b7be0df7bd86f72cdedbdbda4f7b456f62adeb71bd68f7ac46f53ddea03bd3bf7a5b6f441de859bd01779ffef2d3de445bc85b78f36f1b6de27dbc333785eef063ddfe9bbe6b77b86ef40dde63bbbb376f6eede7ddb45bb5d776aa6ed45dd9b9bb34376566eca0dd923bb23b761a6ebf8dd7a3bae5775966eabddd52dbaa437534eea4bdd455ba7bb74ca6e92bdd215 64 |||
block 0xc203383e6f07bee0eedc1dab83adf0755e0e21c1a9f8344f067ae0c9bc18838308f060be0b4bc14f38277704a6e08f9c107381f7f0320e05e7c079780a1f00f8e0101c014f8011f0014dfff3bff637fdd6ff8adfefdbfdbf7f896feafdfcabbf91b7f206fdd7dfb97bf6c37e8d6fd05df9edbf27f7de86fbcddf6edbed877da96fa92df507be9a37d1defa17df3d5be61f7cc26f92ddf1d7 64) |||
(block 0xc68638cfd719ace3329c64738c7f718dde3107c602f8bef7174be2e37c5beb8b4bf1619e2ba3c573b8abd71568e2a71c537b8a4b71466e2897c50c389cd71394e26dbc4c738970712b6e254fc492b8917f1205e232dc462b88b67115de2267c44878872f10b5e209fc3fe387a870e6ce1c61c389386c5f0d22e1a27c32e785d170b90e171bc2dbf859570b1be14ffc282b845a70875e1079 64 |||
block 0xcaa4b954072a56e5471ca85f9504729c9e52fdca5bf94a2f2906e51b3ca1ff9385f2708e4dffc9bab935a7263ce4b9bc969b92ca72576e4ab7c90bf91fe723d2e4751c8e6791abf231ee45e9c8b979168722c1e44b7c896390ff721e0e4319c8627909df210ee3dafc7b178f53f1e62e3c89c78fb8f0bf1dd8e3babc76eb8ed771d8ae39b9c71ff8df371bdde373dc6ac78d4871a48e3485 64)) |||
((block 0xcebeb9d5df3ab8e7541cea2f9d2373a07e73d3ce55b9ca2738bde70dfce0279ba373677e6c71cd7f39ae1f35a5e6ac7cd5539a9cf3467e68c9cd0a399f6733e0e67a9cce8799bbf332fe65e7ccbb7996f732c0e654bcc923990df31fde63e3cc77f98daf31a3e6245cc08f980772fabe5f51cbda79769f2ec4e5d59cb9f39730f2d8fe5addcb54396a272c5de57cbcaf37958572ae9e5579 64 |||
block 0xd301fa5ed74b5ce962fd2c0ba528f4a12e93add2677a4bff497ce92e7d235fa40a747c0e8f5dd1e07a3b3746fde8defd1b73a35974655e8c8dd185ba2e774583e8a95d14efa26df4487e88f1d118fa1e274367e8603d0b77a16a742cee848fd08bfa0fe74184e82d3d0487a05c74097e80f9d00379fdb73f3be7dabcfb279f4573e7be7bd1cf5039e98f3c9be78fbcf1739da773b27e7607 64) |||
(block 0xd75a3aea6f5d23eb98dd730fae5a75ca5eb771d6bcbad4c75a53eb47dd67abacdd75918eb153d6187ac11757bfeaf01d5ccbab82f566feac6dd5833aad975558eaa75d5383aa32f543bea853d4f7ba9d77535aea6a9d4b4fa8eef51d1ea325d4627a887750c6ea181d41d7a82ef503cea043d3fbba7f174fd0e9f0bd3bfba768f4e3be9c59d3763a6c6f4d7ee998fd32d7a64474c4ce9827 64 |||
block 0xdbc83b78d76dc1edb17db2e7b62e76c3bed85fdaf87b5e376b78ed643dac1bb565769bced31fda4fbb49376911ed1d5da393b4487687eed0c1da117b3e6f6707ecdf7d997fb3197660becb57d9607b2927650cec9bfd919fb22376437ec7f1d8f77b1e176368ec653d89a7b0d7f6191ec30bd856fb0ac76137ec1c7d8383b062f60b6ec143d80b3afe7f5fb4ebf51d7c3faef075dd1ebb0d 64))) |||
(((block 0xe01e3c02a78048eff47dfe5fbfc177eefefcb9df70fbead77d2defa37df44bbe8677cc4ef983df26bbdebf7bb6ef665deaafbcf2f79d9ef371de5abbc9177910ef15bde0d7bbe377742eee07ddb1fbb36f7604eebf1dd72fbac077571eea4ddd3e7ba6f774aeee909dd1bfb9ca77364ee675dcaffb95e77208ee3e1dc7b7b8c3f7184ee2e5dc337b80e7700dee015dc007b7db76f77edeb3 64 |||
block 0xe4c9bc8aaf9092f210de41dfc838f8f96f1ecde3957c70e78dfef1ba9e315fc62478c39f1861e2f5bc5e0f8b97f16dbe2bbfc571f8aa4f1483e2847c4f3f89c9f1297e229bc43ff87f5f0edde1ccbc38a78699f0cd9e18dbc30978609f0be9e1677c2a078522f09d9e12e7c256f847df08bfe108fc1abf8351f05d7e0abfc106f81b3f0301e0597c0acf812cf01f9e03c3c05a78093f010f 64) |||
(block 0xe86afd0d17a157f4273e84cfd08c7a0faf41dde8307d048fa052f4087e801fcfe779fb3f3e71e7b7bcf6979ec3f3d7be7a8bcf0679dc1f3a7be73fbce68f9cc2f3943e703bcdb679b3cf3643e6bbbcd51f9a1ff3403e64fbcc9079914f31ede63c3cc3c79842f2fd1e5eefcbd4f9731f2e5de5c8bcb80f96c5f2c89e580bcaccf958df2a6de5247ca32793aaf2743e4e33c9c079365f2665 64 |||
block 0xecb1fd95f7b2bbf6523ec9ffd921fb17df61f3ec1d7d8397b051f608bec09fd804fafd9f5f5febd93d7857aea4f5cb3eb913d714fad96f5af1eb3afd6687ac94f5899eae63d5ba7ab56f55e1eab87d5427aa0ff538fea6e3d4d97a997f5317ea48bd489fa904f5023e9db3d3b4fa74bf4e43e9a3bd32dfa57df4ab9e910bd21b7a3caf4753e8e6bd1be7a337f45bbe8997d105fa1dbf43b1 64)) |||
((block 0xf0977e128fc224f842bf0827e101fc1d9f82dbf0587e04f7c083f80e3f0107dff6fbf9ff7efdefb43df297be28f7c4bef7fbdeed7bd80f7a71ef3abde67fbcb4f78b5ef0abde13fbbebf76e7eed93dd8cfbaecf7513eea0fdd2cfba3ef736fee4e7dc81fb88bf70d5ee16fdba87b6d8f6d6feda73db46fb62df6c2bed7d3daecfb5c4f6b4ded56fdaa97b48cf68bfed05fda08fb3f9f66c7 64 |||
block 0xf462be8bdfd145fa207f4373e82afd025f9ebff3bdbe7757ce75f9c4ff3893e6ecfcdaff9b1df35c3e6617cc4af986bf309be60bfcbfff970ff2d8fe5a2fcafaf9565f278fe4db7c995f92d7f2447e461fc875f90d3f213be3f8fc7c1f8f29f1db7e3557c6a7f8d19f19f7e3077c5f3f8b33f150be290fc506f8971f126be2267c3cbf8791f0ef3e1b77c350f869bf0c83e182fc2f9f85c9 64) |||
(block 0xf965ff2a4fe4b3fc7e1f8c4bf16cfe261fc421f8543f05bfe018fc00df7f2befbe7df34fbdebf7ba7ef1c7ddfcfbb9ff764feeb7fdd66fb9d7f728fedf7fdbadfb72bf6e03ed6f7dab1fb4e5f6827ecf77d9b5fb329f65e7eca67d8c2fb0d1f6197ebf27d75dfae9df5d23eb957d6a9facdbf5963eb267d631faad7f5567ea3c7d460fa897f50cfe9f2fd3bbfa65df4c4fe9737d24dfa447 64 |||
(block 0xfded7fbbcff75bfee75fdc07fb68ff6cefeccbfd7b7faa47f51efe92ffd0bbf9ea7f3b3fe72bfccb3f96c7f28dfe49dfc8f3f8f8ff1e8fe269fc413f874ff0d4fe083fbf63f7c57ef5dfde43fbc1bf76cfeecafdc9ffb60ff6affecc0fd77dfaeb3f58e7eaadfd549faa3ff53a7ea4afd44dfa6f7f4bafe948fd255fa47bf4537e8a0fcf43f9e57f3b5fe747fcd81f9ad3f32bfe5eefcb53 64 |||
block 0xfffcbffd6fff8fffeddffccbff397fe6fffcc7ff917ff0affd8bffac3ff50ffe9a7fd25ff97fff203fe2b7fc29ff829fef9ffdec7fb57ff685fecabfd8c7fb0cff55ffe9fffd39ffa07ff33dfe60ffc8eff8cfff103fe1d7fc1e7f839fef89 40)))))))

theorem cert : ((31 ||| sieve ||| checked) &&& ((1 <<< 524288)-1)) == ((1 <<< 524288)-1) := by
  decide +kernel

theorem filt_ok (x y : ℕ) (hy : y < 6800) (hp : 0 < y) :
    (filt (x^2+y^3)).testBit y = true := by
  have h : (((1 : ℕ) <<< 6800)-2).testBit y = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_succ (x := 1)
      (Nat.one_lt_two_pow (by omega))]
    have h1 : (1 : ℕ).testBit y ≠ true := by
      intro ht
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
      omega
    simp [hy, Bool.eq_false_iff.mpr h1]
  unfold filt
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,
    row_ok 64 7 x y (by omega) (by omega) hy⟩,
    row_ok 63 7 x y (by omega) (by omega) hy⟩,
    row_ok 55 7 x y (by omega) (by omega) hy⟩,
    row_ok 13 10 x y (by omega) (by omega) hy⟩,
    row_ok 17 9 x y (by omega) (by omega) hy⟩,
    row_ok 19 9 x y (by omega) (by omega) hy⟩,
    row_ok 23 9 x y (by omega) (by omega) hy⟩,
    row_ok 29 8 x y (by omega) (by omega) hy⟩,
    row_ok 31 8 x y (by omega) (by omega) hy⟩,
    row_ok 37 8 x y (by omega) (by omega) hy⟩,
    row_ok 41 8 x y (by omega) (by omega) hy⟩,
    row_ok 43 8 x y (by omega) (by omega) hy⟩,
    row_ok 47 8 x y (by omega) (by omega) hy⟩,
    row_ok 53 8 x y (by omega) (by omega) hy⟩,
    row_ok 59 7 x y (by omega) (by omega) hy⟩,
    row_ok 61 7 x y (by omega) (by omega) hy⟩,
    row_ok 67 7 x y (by omega) (by omega) hy⟩,
    row_ok 71 7 x y (by omega) (by omega) hy⟩,
    row_ok 73 7 x y (by omega) (by omega) hy⟩

def Good (w : ℕ) := ∀ p x y : ℕ, 5 ≤ p → p < 524288 → Nat.Prime p →
  Nat.Prime (1106884-p) → 0 < y → y < 6800 → p*(1106884-p) = x^2+y^3 →
  w.testBit p = true → False

theorem merge {u v : ℕ} (hu : Good u) (hv : Good v) : Good (u ||| v) := by
  intro p x y a b c d e f g t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  exact t.elim (hu p x y a b c d e f g) (hv p x y a b c d e f g)

theorem divGood (k d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 1052) :
    Good (compRow k d ||| shiftCompRow k 1106884 d) := by
  intro p x y a b c hq e f g t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  rcases t with t | t
  · exact not_prime_of_testBit_compRow lo t c
  · exact not_prime_sub_of_testBit_shiftCompRow lo (by omega) t hq

theorem blockGood (v n : ℕ) : Good (block v n) := by
  unfold block
  induction n with
  | zero =>
    intro p x y a b c d e f g t
    simp [marks] at t
  | succ n ih =>
    rw [marks]
    apply merge ih
    intro p x y a b c d e f g t
    dsimp only at t
    split at t
    next he =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at t
      have eq : (v >>> (19*n)) % 524288 = p := by omega
      rw [eq, g] at he
      have hf := filt_ok x y f e
      rw [he] at hf
      simp at hf
    next => simp at t

theorem lowGood : Good 31 := by
  intro p x y a b c d e f g t
  have h : 31 < 2^p := Nat.lt_of_lt_of_le (show 31 < 2^5 by omega)
    (Nat.pow_le_pow_right (by omega) a)
  rw [Nat.testBit_lt_two_pow h] at t
  contradiction

theorem sieve_ok : Good sieve :=
  (merge (merge (merge (merge (merge (merge (merge (divGood 19 2 (by omega) (by omega))
(divGood 18 3 (by omega) (by omega)))
(merge (divGood 17 5 (by omega) (by omega))
(merge (divGood 17 7 (by omega) (by omega))
(divGood 16 11 (by omega) (by omega)))))
(merge (merge (divGood 16 13 (by omega) (by omega))
(merge (divGood 15 17 (by omega) (by omega))
(divGood 15 19 (by omega) (by omega))))
(merge (divGood 15 23 (by omega) (by omega))
(merge (divGood 15 29 (by omega) (by omega))
(divGood 15 31 (by omega) (by omega))))))
(merge (merge (merge (divGood 14 37 (by omega) (by omega))
(divGood 14 41 (by omega) (by omega)))
(merge (divGood 14 43 (by omega) (by omega))
(merge (divGood 14 47 (by omega) (by omega))
(divGood 14 53 (by omega) (by omega)))))
(merge (merge (divGood 14 59 (by omega) (by omega))
(merge (divGood 14 61 (by omega) (by omega))
(divGood 13 67 (by omega) (by omega))))
(merge (divGood 13 71 (by omega) (by omega))
(merge (divGood 13 73 (by omega) (by omega))
(divGood 13 79 (by omega) (by omega)))))))
(merge (merge (merge (merge (divGood 13 83 (by omega) (by omega))
(divGood 13 89 (by omega) (by omega)))
(merge (divGood 13 97 (by omega) (by omega))
(merge (divGood 13 101 (by omega) (by omega))
(divGood 13 103 (by omega) (by omega)))))
(merge (merge (divGood 13 107 (by omega) (by omega))
(merge (divGood 13 109 (by omega) (by omega))
(divGood 13 113 (by omega) (by omega))))
(merge (divGood 13 127 (by omega) (by omega))
(merge (divGood 12 131 (by omega) (by omega))
(divGood 12 137 (by omega) (by omega))))))
(merge (merge (merge (divGood 12 139 (by omega) (by omega))
(divGood 12 149 (by omega) (by omega)))
(merge (divGood 12 151 (by omega) (by omega))
(merge (divGood 12 157 (by omega) (by omega))
(divGood 12 163 (by omega) (by omega)))))
(merge (merge (divGood 12 167 (by omega) (by omega))
(merge (divGood 12 173 (by omega) (by omega))
(divGood 12 179 (by omega) (by omega))))
(merge (divGood 12 181 (by omega) (by omega))
(merge (divGood 12 191 (by omega) (by omega))
(divGood 12 193 (by omega) (by omega))))))))
(merge (merge (merge (merge (merge (divGood 12 197 (by omega) (by omega))
(divGood 12 199 (by omega) (by omega)))
(merge (divGood 12 211 (by omega) (by omega))
(merge (divGood 12 223 (by omega) (by omega))
(divGood 12 227 (by omega) (by omega)))))
(merge (merge (divGood 12 229 (by omega) (by omega))
(merge (divGood 12 233 (by omega) (by omega))
(divGood 12 239 (by omega) (by omega))))
(merge (divGood 12 241 (by omega) (by omega))
(merge (divGood 12 251 (by omega) (by omega))
(divGood 11 257 (by omega) (by omega))))))
(merge (merge (merge (divGood 11 263 (by omega) (by omega))
(divGood 11 269 (by omega) (by omega)))
(merge (divGood 11 271 (by omega) (by omega))
(merge (divGood 11 277 (by omega) (by omega))
(divGood 11 281 (by omega) (by omega)))))
(merge (merge (divGood 11 283 (by omega) (by omega))
(merge (divGood 11 293 (by omega) (by omega))
(divGood 11 307 (by omega) (by omega))))
(merge (divGood 11 311 (by omega) (by omega))
(merge (divGood 11 313 (by omega) (by omega))
(divGood 11 317 (by omega) (by omega)))))))
(merge (merge (merge (merge (divGood 11 331 (by omega) (by omega))
(divGood 11 337 (by omega) (by omega)))
(merge (divGood 11 347 (by omega) (by omega))
(merge (divGood 11 349 (by omega) (by omega))
(divGood 11 353 (by omega) (by omega)))))
(merge (merge (divGood 11 359 (by omega) (by omega))
(merge (divGood 11 367 (by omega) (by omega))
(divGood 11 373 (by omega) (by omega))))
(merge (divGood 11 379 (by omega) (by omega))
(merge (divGood 11 383 (by omega) (by omega))
(divGood 11 389 (by omega) (by omega))))))
(merge (merge (merge (divGood 11 397 (by omega) (by omega))
(divGood 11 401 (by omega) (by omega)))
(merge (divGood 11 409 (by omega) (by omega))
(merge (divGood 11 419 (by omega) (by omega))
(divGood 11 421 (by omega) (by omega)))))
(merge (merge (divGood 11 431 (by omega) (by omega))
(merge (divGood 11 433 (by omega) (by omega))
(divGood 11 439 (by omega) (by omega))))
(merge (divGood 11 443 (by omega) (by omega))
(merge (divGood 11 449 (by omega) (by omega))
(divGood 11 457 (by omega) (by omega)))))))))
(merge (merge (merge (merge (merge (merge (divGood 11 461 (by omega) (by omega))
(divGood 11 463 (by omega) (by omega)))
(merge (divGood 11 467 (by omega) (by omega))
(merge (divGood 11 479 (by omega) (by omega))
(divGood 11 487 (by omega) (by omega)))))
(merge (merge (divGood 11 491 (by omega) (by omega))
(merge (divGood 11 499 (by omega) (by omega))
(divGood 11 503 (by omega) (by omega))))
(merge (divGood 11 509 (by omega) (by omega))
(merge (divGood 10 521 (by omega) (by omega))
(divGood 10 523 (by omega) (by omega))))))
(merge (merge (merge (divGood 10 541 (by omega) (by omega))
(divGood 10 547 (by omega) (by omega)))
(merge (divGood 10 557 (by omega) (by omega))
(merge (divGood 10 563 (by omega) (by omega))
(divGood 10 569 (by omega) (by omega)))))
(merge (merge (divGood 10 571 (by omega) (by omega))
(merge (divGood 10 577 (by omega) (by omega))
(divGood 10 587 (by omega) (by omega))))
(merge (divGood 10 593 (by omega) (by omega))
(merge (divGood 10 599 (by omega) (by omega))
(divGood 10 601 (by omega) (by omega)))))))
(merge (merge (merge (merge (divGood 10 607 (by omega) (by omega))
(divGood 10 613 (by omega) (by omega)))
(merge (divGood 10 617 (by omega) (by omega))
(merge (divGood 10 619 (by omega) (by omega))
(divGood 10 631 (by omega) (by omega)))))
(merge (merge (divGood 10 641 (by omega) (by omega))
(merge (divGood 10 643 (by omega) (by omega))
(divGood 10 647 (by omega) (by omega))))
(merge (divGood 10 653 (by omega) (by omega))
(merge (divGood 10 659 (by omega) (by omega))
(divGood 10 661 (by omega) (by omega))))))
(merge (merge (merge (divGood 10 673 (by omega) (by omega))
(divGood 10 677 (by omega) (by omega)))
(merge (divGood 10 683 (by omega) (by omega))
(merge (divGood 10 691 (by omega) (by omega))
(divGood 10 701 (by omega) (by omega)))))
(merge (merge (divGood 10 709 (by omega) (by omega))
(merge (divGood 10 719 (by omega) (by omega))
(divGood 10 727 (by omega) (by omega))))
(merge (divGood 10 733 (by omega) (by omega))
(merge (divGood 10 739 (by omega) (by omega))
(divGood 10 743 (by omega) (by omega))))))))
(merge (merge (merge (merge (merge (divGood 10 751 (by omega) (by omega))
(divGood 10 757 (by omega) (by omega)))
(merge (divGood 10 761 (by omega) (by omega))
(merge (divGood 10 769 (by omega) (by omega))
(divGood 10 773 (by omega) (by omega)))))
(merge (merge (divGood 10 787 (by omega) (by omega))
(merge (divGood 10 797 (by omega) (by omega))
(divGood 10 809 (by omega) (by omega))))
(merge (divGood 10 811 (by omega) (by omega))
(merge (divGood 10 821 (by omega) (by omega))
(divGood 10 823 (by omega) (by omega))))))
(merge (merge (merge (divGood 10 827 (by omega) (by omega))
(divGood 10 829 (by omega) (by omega)))
(merge (divGood 10 839 (by omega) (by omega))
(merge (divGood 10 853 (by omega) (by omega))
(divGood 10 857 (by omega) (by omega)))))
(merge (merge (divGood 10 859 (by omega) (by omega))
(merge (divGood 10 863 (by omega) (by omega))
(divGood 10 877 (by omega) (by omega))))
(merge (divGood 10 881 (by omega) (by omega))
(merge (divGood 10 883 (by omega) (by omega))
(divGood 10 887 (by omega) (by omega)))))))
(merge (merge (merge (merge (divGood 10 907 (by omega) (by omega))
(divGood 10 911 (by omega) (by omega)))
(merge (divGood 10 919 (by omega) (by omega))
(merge (divGood 10 929 (by omega) (by omega))
(divGood 10 937 (by omega) (by omega)))))
(merge (merge (divGood 10 941 (by omega) (by omega))
(merge (divGood 10 947 (by omega) (by omega))
(divGood 10 953 (by omega) (by omega))))
(merge (divGood 10 967 (by omega) (by omega))
(merge (divGood 10 971 (by omega) (by omega))
(divGood 10 977 (by omega) (by omega))))))
(merge (merge (merge (divGood 10 983 (by omega) (by omega))
(merge (divGood 10 991 (by omega) (by omega))
(divGood 10 997 (by omega) (by omega))))
(merge (divGood 10 1009 (by omega) (by omega))
(merge (divGood 10 1013 (by omega) (by omega))
(divGood 10 1019 (by omega) (by omega)))))
(merge (merge (divGood 10 1021 (by omega) (by omega))
(merge (divGood 9 1031 (by omega) (by omega))
(divGood 9 1033 (by omega) (by omega))))
(merge (divGood 9 1039 (by omega) (by omega))
(merge (divGood 9 1049 (by omega) (by omega))
(divGood 9 1051 (by omega) (by omega))))))))))

theorem checked_ok : Good checked :=
  (merge (merge (merge (merge (merge (merge (blockGood 0x269e04c34093e81271024be0479c08e1811690228a043c4081e8101f01f4203d34076a80e7501cae033ec065980bc3016ae02d44058d80ad9014ce0287c04f1809590125e0229404348085d0104e0203c038f806b900d060193402e78059300a2a013f40263804a9008920109401e5803ad006ee00c74015580281004d20082400fb801cd002c20041c0080800c500112001c400298002f 64)
(blockGood 0x54ca0a364146082897050ce0a16c141e8280d04fc609f4413e28276b04ea6099a413258260f04ae6094f4127a8249b048fa090a411ea822f70454608a7411338224f043ea087a410eb82195042fa0857c103181fd303f3a07e440f5681e1703af60746c0deb81b830359206ac40d4381a69034a2066d40cd18183b02faa05e940bcf816b502cda0560c0ab281529029ce052c409ec81367 64))
(merge (blockGood 0x827e1048420308402b07e760fbfc1f4383e8107c1e0f8241ebc83d19078e20f0d41da283b03075ca0e7ec1ccd83929072460e15c1c258377f06e920dc041b74836d106d5a0d94c1b1a835b706b320d4241a7883491068aa0d0dc1a0983401067420cd7c1976832b70651a0c97418b3830b905ff20bf6c17e182f0905da60ba5c171282d7105a9a0b36c164f82c810579a0ae8c15aa82ab9 64)
(blockGood 0xb37a166c42ccf859990b2ea164842c6f858c70b0da160ac2bf7857d10af4215ddc2b7f856e70ac96158cc2afe855790aa1a150d42975852e50a4321484c286a850c90a12613f6427b384f4909c6a1385c26fc84d51098fe12fa4258584a81094061279424ef849730917211fb423d28470f08da611a74231e845e308b5a113e42225843eb0876a10ea421a784337084fa108bc20f384193 64)))
(merge (merge (blockGood 0xe7be1ce1439b08735b0e4761c85c38e1871870e2ba1bf8c37b286e330dbee1b70436bf86d2b0da4a1b434366586c9b0d91e1b16435c386b270d3c61a62434a38692f0d2521a2c4342b868090cf9a19e14338c8667d0cc76197fc32ab865390c9ee1928c31f4863b30c5fe18b5431528629f0c4961889c3110861c70c3221808c2fea85ed90bd16178ac2f0985db90b9f21703c2d08859db 64)
(blockGood 0x117fa22fdc45d488af5115ae22acc44c0889451124e224244469887dd10f4221c5c4367886b710c7e21434424a88483108ca20f9c41b4883331063620bf4416f88261104862087c40528804b100422000c3fe687f790fdf61fa9c3f4d87e2f0fb6e1f4cc3e5187c310f80e1efa43dcd87b3b0f53e1e92c3cec879cd0f17e1e2843c1a877f90ef9e1dc0c3ad0875770e9561d2343a168741b 64))
(merge (blockGood 0x148ae2908451f28a3c7146e628a5450d28a18d141e227ecc4fca89f2f13b52274c44e7189cbf138ca2708c4e0889b931371a2684c4cca898c31310e260544bbf8972512df625a844b328962f12bf2256044a9389521128da2513c49ee8933b124ae2476448e0891bb1230a24584486288fd511f6e23da447a288f2d11d5e239e4473988e1f11bea2369c469188d0b11956231ec463788c39 64)
(blockGood 0x1826e303bc604d8c07d180ca2ff3c5fc38bed917cfe2f96c5e6a8bc5d178062ee5c5dad8bb3d1757e2e79c5c9c8b9151710a2df2c5b4f8b5bb16b5e2d5e45a0b8b345166062cb1c59098b1b3161da2c2c4580a8affd15f762bba457478ae5915c9a2b2a4561b8abc5155562a77c54e08a9a3152862a41c546b8a85f1503a2a01453d58a72d14e1e29aec53488a5e914b4e2924c523a8a463 64))))
(merge (merge (merge (blockGood 0x1bda237a846f2c8de291bc16375bc6e428db6b1b57a366d46c6b8d8bf1b046360446b9f8d7211abea355dc6a918d44b1a8663509c69a18d2fb1a5c634a0c691a8d1bd1a2ae3413c68098cfb319f363359c66a48cd1f199123313465e18ca73192fa325ac64a08c905191aa322dc64468c85718e0e3188c62a88c5091897631244622a8c4011877e30e0c61b28c3471859e308fc60e68c173 64)
(blockGood 0x1fd3e3f9ec7f018fd851fa323f4347e7d8fc651f8523eec47d968fa971f23a3e2dc7c168f7791ed363d82c7adb8f58d1ea063d28c7a428f4251e6b23c89c78d78f0cb1e06a3c0bc77608ee731dbae3b39c75b08eaad1d4e23a8bc74b48e8af1d1523a06474008e7d71cf8a39cbc735b8e6ab1ccea398fc73108e5851c8a638ffc71e48e39f1c37e385c470798e0451c00637e146fb98ded7 64))
(merge (blockGood 0x2403a47e348fb191f4b23db247b348ed691d8323aa64700c8dfe91bc72366e46cc48d2f919a5232de463f48c3f918612301a45cbc8b799154f224fe4493c88b8911352210243fdc87da90f6121d8a43a24872990e1721b26434fc860c90b952154a429d484fb90967212b6424ac8456907f920eba41a448318905f520a5e4139c824690259204764085c80e4901332016a3fe3c7f798febd 64)
(blockGood 0x27bb64f2d49dc793b2f276224ebcc9d4093a57273d64e53c9c599387d270ca4e17c9c23937c926f1a4da149b12935e926b124d5349a8e934c32696e4cf4c999e9317b262724c364979a92ee725d4a4b9a4971392deb25ba64b6d496b092d19259964a4ec93fb927df24f0a49d849383926ad24d1e49a2493389265924c764967c924b9236524616489d490ec921432413648254903b9205f 64)))
(merge (merge (blockGood 0x2af5255db4ab23956232ab62552d4aa15953e32a78a54d34a97f952f32a40654734a8da950b929fce53ce4a79094ea329cc253834a6d994d41299ce5318ca5f894b19295ba5285ca4cc9484f28fa251efca3c19474128e0a51b3ca3529460f28bbe51764a28f94477286f650da4a1ae9428b2847a5087ca10c941c5283725060ca0799406f280ba500849fb693f4927d964fa3c9f3e93df9 64)
(blockGood 0x2e6de5c9e4b91e970ff2e1b65c354b81696fc72df525bafcb6bd96cdf2d98e5b184b62496b412d62e5a944b519969d32d32e5a32cb429967f92cf2659d74b393966c12cd5e59a8cb336965292c9ce5924cb21c963612c6b658c94b1689626b2c42e5867cb04b9605b2bff657dacaf4c95e392bbee57764aed495d9d2b95a57254adf095bab2b5b25696cad2a959e32b31e563b4ac5895893 64))
(merge (blockGood 0x3191262f54c5c998b573167e62b1cc55d98a31313de625f4c461988ab3114a62234c413987af30e0e616dcc254984493074260ddcc1b29833b3061660b3cc15898293304de608ccc0a19813d3020260044bffc97eb52fd525f8dcbefd97d2f2f9e65f39cbe3a97c032f7b25ee14bda797a7d2f4a65e52cbc87978cd2ef4e5de24bb79976932ec8a5d80cbaf2975a32eae65d44cba68973ed 64)
(blockGood 0x352f66a574d3eb9a7ad34efa69cecd3649a6ab34c12697dcd2cb9a3f33477a68c24d1609a20d341fe67fdccfdd99f4333dd267b2ccf5999e8933bf267784ce9099c5b338aa6707ccdee99b2f332c26641ccc7a9985f330b265f84cbde9972732d2e65984cb2a9963d32c6e6587ccab5994db329326506cc9fe9929b32506648a4c8699900731f5a63d64c79a98f1131c42635b4c6ad98d31 64)))))
(merge (merge (merge (merge (blockGood 0x3891a7118ce2289c42d386e670a3ce1449c1cf3837a705ece0a29c139381fa70244e0369c0553806e6fee4df919bec337cd26f7c4ded19bd7937a026f1c4dd969bb093759a6eabcdcd39b9653720a6e0ccdc019b7c136b866d67cdab49b515369b26d25cda0c9b3fb367ba6ce84d9c49b2d53629e6c1dcd7f69af8d35de26ba74d69d9ad1735a226b384d64c9abe5357166ac4cd5269aa11 64)
(blockGood 0x3bd8277a14ef369de673bc327784ceee89dda13bb36771bcee289dbbb3b74676c7ced839dae93b5a276934ecf09d9c33b36e76574ec5a9d8af3b0e675e84ebb29d75f3adce75a64eb2e9d5673a9de752b4ea389d4173a7ce74da4e9a89d3273a402747ece8979d0f93a17a74204e83a9cf2b39cca7391ce7029cb3b395fe72b0ce4b69c93d3918a7229ce4059c71b38d4671a74e2e89c4db 64))
(merge (blockGood 0x4085280f3d01aba022b403d2806b50091a00e74011a7f91cfe609fb653f5927e9a4fcfe9f9f73f21a7dffcfbed9f7693ee7e7dcb4facd9f5893ea227d3b4fa649f46f3e8427d054f9929f2713e46a7c7e4f8d59f16f3e2c67be24f70d9edfd3d9ba7b02cf5f39ebe13d61e7aad4f54e9ea433d4027a534f4979e9113cf2e79db4f3809e67d3ca2a790c4f2039e3ad3c6a6783a4f0059dff3 64)
(blockGood 0x441ca8837d1060a202543efa87dc50f55a1e6f43c8a8765d0ebca1d43439ba8711d0da2a1a9143456865050c91a1905431da862ad0bcea177f42e1a85a250b17a150f429a68506509f1a13834259e848fd0919a11df423528452507eda0fbd41e4e83b4d075aa0e614196e82b750559a0a6541482827fd046ca08854104a81fbd03f4a06f340d328198d0307a060340a26813ed0244a044d 64)))
(merge (merge (blockGood 0x48cee918a522e1a451b489e29134d2212a43b34871290dad2116a40bf481429017d1f45a3e4347aee8f1bd1df8a3b79476e68ea0d1d32a38eb471828e13d1c0ca378346e528da4d1b46a368746c5a8d0751a0ba33d5467868cd2d1936a315f461aa8c06d17a4a2dc345b1a8b425162aa2b8f456228abb51549a2a5d4538e8a62d144aa27cf44e6689bc512bba25534494a8912d11d7a22d7 64)
(blockGood 0x4c62a98b0530f1a61a74c1e6983553043a60814c0969803d2f7da5ebf4bd4e977252eb7a5d3f4ba069728d2e36a5bcb4b6ee967652ce6a59914b2b6965552c8fa58294b02e9602d2beda56314aa82952c52a46a54694a82a94d9d29a4a52954a3b69467d2893a50794a0e6940dd27cda4f2f49cea938cd26b6a4d6149a62934ad2659a4c53497c292e1d2521a4a254943291cc5235fa46a1 64))
(merge (blockGood 0x504bea082d4102a81c35030ea0365401ea801f5001aa00053ff1a7ebd4fd329f4dd3e4da7c654f8829ecfd3cfaa79d74f1b69e2053be6a77374ee0e9db8d3b56a76834eca69d7553a84a74e54e7de9cca53946a72754e3b29c47d3838a6fd54de1e9bbc53700a6d2f4d8f69ae7535c2a6b7f4d6ce9acad3547a6a5f4d12299c45337ca665d4cc8a99885330da64d74c8469901531b4a634b 64)
(blockGood 0x5447ea889d50feaa18553ffea7f854fc9a9f6953eaea7a5d4f3ca9de353a3aa73fd4e70a9c9f5381ea69ad4cf9a99cf532f6a655d4c3fa984952faea5d654b82a965152b3aa55854aada95015285ea4ef549c9a92e5524aaa48ad48cda916551f82a3ab54738a8e2f51c22a35754684a8ccd5178aa2bcd456aa890d5120ea223d443ea87e150de2a1a754321a85bf50a52a0e8d4189a82a1 64))))
(merge (merge (merge (blockGood 0x5847ab089560fdac1dd5826ab03e5603dac05d57f52afc355f2fabe5957c0aaf7b55ee1abcfd57982af25d5e3fabc0d576d6aed355cdaab98b5708eae0bd5bd5ab79356ea2ada155b27ab60d56baead4ed5a73ab4ab568d2ad03d598cab2a75648eac7555890ab0cd55f2aaba355725aad67557feaad155557aaa3d5537eaa60d54b5aa94d55216aa235540aaa76d5492ea91e5520faa353 64)
(blockGood 0x5c24eb83356fc7adef35bbbeb74356e77adc9b5b88eb6fb56d9cadb2d5b5eeb6b056d5dada435b312b62dd6b44ad55d5aaa2b54cd6a5dad4855a7aeb4c8d6973ad2a55a1d2b431567e7acfb159dbeb374566d0acd9b59b06b33256658acc575982ab2e5d6577acac559512b26dd64cfac94b59242b22d5641eac7e358f72b1df563afac72958c36b180d62ecac5a35892ab11c5620eac345 64))
(merge (blockGood 0x603fac04ad807aaffab5fda6bf9857e4cafc095f7fabef1d7d41afa595f3dabe79d7ce7af9a55f2eabe2757bd3af6275eb2ebd53d7a9baf3b75e756bcb7d7918af2075e3a2bc3fd7816aef975de86bba8576cfaed575d99abb0ad75ebaeb415d472ba59d74adae92b5d196ba0ed73b4ae75d5ce7eb9b957348ae6195cb72b951d7297ae4995c6feb8d0d7138ae21d5c40ab876d70d5ae151 64)
(blockGood 0x641e6c824d902bb1ffd63e9ec79658ec0b1d4b63922c71e58db5b1a396338ec66bd8c98b184162f56c59e58ae5b154d629c2c51158908b118d62236c427587c7b0f4161beec37c586f5b0db561a86c34658656b0c836188ec30a585fcb0b9f6167ec2c858575b0a4f61432c283584f7b093b61156c20b583b3b070d60d12c19c5830eb054560a06c13358227b03dd6077ec0a65810db0203 64)))
(merge (merge (blockGood 0x67feacfe259f55b3de56774acec3d9d5db3a73673c6ce5c59ca3b3911671f2ce2659c3ab375566e92cd9f59b11b360566b56cd64d9a60b34b566886ccb55994fb32216639acc6bd989eb306565f26cbc85977bb2ec165c9ecb9259703b2d9565abecb3e595ecb2ae965596caa2594aeb295765122c9ced9382b25d364acec94ad9280b24c56491ec916591fcb2279644e6c85359097b2129 64)
(blockGood 0x6c36ad838db026b5ff36bf4ad7badaf66b5ea96bc62d7715ae82b5ce76b9aad7235ae1cb5b436b61ad6c1dad29b5a3b6b15ed61cdabc4b57536adf2d598dab1cb56036aaaad4ffda996b51ad6a14ad4115a7b9b4e4d69c8ed379da636b4bd7696eed2dc5a555b4a15693a6d2585a480b48656905ed1c0da333b45bf68b66d106da1fbb437968692d0c7da174b42776843ad0485a069b3ffb 64))
(merge (blockGood 0x7019ee01bdbfd1b7f676fc2edf605bebdb7cf16f7aedee25bdb5b790d6f196de23dbbf3b77c36ef3eddda5bb3fb76016ea9add4a5ba7cb74f36e93edd175ba04b73a96e6aadcb75b968b72b96e296dc3ddb821b70076df8adba65b740b6e2d6db8edb5e5b653b6c236d816dac85b527b69d16d366da655b4acb69056d10ed9fc5b3d7b677f6ce3ed98d5b2fcb64fd6c916d919db22ab621b 64)
(merge (blockGood 0x74d16e99fdd2f4ba5b37497ae921dd228ba3d37467ae8b8dd126ba1b17401ae7fedcf73b9e5173966e6ef5cddbb9b63734f2e693dccdfb997d72dd2e558dca7bb949d727d2e4efdc9a9b934d725aae4255c83bb900571f9ee3e35c799b8e9d71c7ae363dc64fb8c2771812e2bedc48ab887f70efae1765c2e6b859770a4ae1315c21ab83f37073ee0e4dc1c0b82eb70462e0745c0bbb8147 64)
(blockGood 0x792e2f23fde479bc82d7904ef1cdde34dbc65f789eef12ede218bc2ff784c6f05cde065bbff977eaeef925dedfbbd5f7799eef0cdddefbbb4977566ee965dd26bb9bd7718eedd05dacebb4b9768eeed0edd9fcbb3c9765b2ec955d921bb1e37626aec42dd86dbb09f76102ec1d5d801baeef75bceeb6add6c6bad75759e2eb275d61ebaaf3753caea6a5d4aaba90175112ea17dd3a8ba739 64)))))))
(merge (merge (merge (merge (merge (blockGood 0x7d1a6fa07df3b5be7177cdc2f9a95f340be6637cc1ef96d5f289be46b7c8bef9135f208be3cf7c732f8cfdf18abe2497c3def8415f025be0337bf3af7cddef50bde297baf6f74fdee1bbdc2b7b6b2f6ca5ed3abd70f7ad5ef596deb0cbd5417aa46f52ddea4cbd3d97a6fef4d3de989bd2d77a1b2f42ede85abd0af7a002f3b6de6f2bcddf79a6ef32e5e64dbcc957988ef2f3de5c9bca25 64)
(blockGood 0x8178b02e0e0558c0a27811eb0228603e4c07b180f2701e1e037ec06f780ae301566027fc04f3809b70103e0171c022980177001b60003bffef7ffd2ffd4dff7cbfe8d7fb9aff3a5fe17bfa8b7f4e6fe8adfcdfbf9837eefefdd0dfb80bf6c57ed2afd9adfadebf4cd7e916fd155f9dcbf3a77e6cafcd1df919bf2037e3b2fc4c5f886bf0b97de5afba5df6eebed477da22fb1d5f5e3be939 64))
(merge (blockGood 0x85ebf0bbce1764c2e3385c2b0b68e1638c2abb8531309ff613b3c25ab849a70919e11d6c2389846d708cee116dc22c3844d30879610b6c21018408f07f9e0f99c1c4b8384f06b160d14c195d831cb063360bfdc17ef82fbb05d960b3ac163982c2b056760a9ec15258294f052560a44c13e18255f04aa60918c11bf82163042ae07c2c0ee981d1f038ee071ac0d8781a2b0334e060fc0be9 64)
(blockGood 0x899db132de2658c4bbb8961b12b2e255cc49e7892a3121862412c46d588cf71170622d4c4405885471099e2103c41c58823b103861ff2c3ebf87c8f0f88e1ee4c3d7b87a370f2ee1dd9c3bad876fb0ebfe1d55c3aa5874a30e83e1cdac39618723f0e38e1c26c37db86f630de4e1bb1c374586dbf0d9ce1b15c3565867fb0cfde19efc3301865a30c8ee190ec30eb860ab0c06617bec2f65 64)))
(merge (merge (blockGood 0x8e02b1bd863771c6e898dabb1b3ae365ac6caf8d9231b13e35e2c6bb98d68f1a59e33c6c64b18c8f7190e63213c62a18c4b3188ee3102c61518c1fb1807e3000c5fe98bf2b17d662fa6c5ef98ba3f174662e41c5c238b64316b062d30c5a258b3731657e2c19c57eb8af5f15e462b9ec56298ab7b1558e29e8c53778a68f14c2e2916c521b8a3b3145fe2892c4f2789e1f1387e26a6c4d0b 64)
(blockGood 0x923f3247b648eac91819209f23efe4755c8d2b91a0f230be45d2c8b699168b22bae4569c8aa99152f22686444cc887b9102b21dfe437ac863b90bf321456420cc84079074f20cbe40b6c814f90227200a64005c7fed8ffcf1fe4e3ef7c7d6b8fa2f1ef963daac7b318f6031ea0e3d35c7a418f31b1e55e3c9cc78df8f13b1dfa63ba0c76a58eb771d6463a47c739f8e3731c5de3858c70ab 64))
(merge (blockGood 0x959572b15e5607caba3956cf2ad6e5568ca9459521f2a1ce542dca7c594e5329b3e5346ca67b94ceb299be52fbca5a9949eb292b6522fca459948472905e51edca2d3944c32887e50dfca18394217282f65013c9f4993d07279664ef3c9db193a97273064e15c9ba7936ef26d364d25c99af9332f264c64c3ec98479302325d764b9cc973392c9f258c64ac7c939d9263f24bee4950c9253 64)
(blockGood 0x9970732b3e6549cca87991df3207663f9cc77b98e9731cfe6393cc6c798b8b3169e62b2cc45d988af311466210cc29b983ff306066084cc00797f8b2fd4e5f3acbe6397b9b2f4c65e89cbcef979432f1f65e14cba5b973a32e6b65c22cb82d970072ded65bc8cb6d796d7f2d9365adbcb58d96a2b2d31e5937cb215962ff2c5e658a1cb0a195ef72bd5e5766cae8b95bbb2b5965682cace7 64))))
(merge (merge (merge (blockGood 0x9e40b3c4fe77f7cef8f9dd573ba1e770acecdd9d8173ae0675b1ce93b9cecf39c7e72b1ce4af9c80338f767128ce19d9c293381de701dcdf6f9bd3b37a5e6f2acde199bb7f3733e6e5ecdb8b9b6e736d266d8ccda239b40b3655e6c6fcd7e39af4f35e3e6b79cd5eb9a7e734e3669b7cd2a39a3eb347a668cdcd0c99a103340b667bcccecb99c9b338d666ccccd03999bf332466624ccc37 64)
(blockGood 0xa262f44a068934d1131a208343eae8781d0e67a1c27435de8682d0c0fa177742cf6855fd0aada13f34264e849fd0891a0feb41fbe83dfd0675a0c674186e82fbd05f1a0b474150e8229d0411a077b40c86815ad0297a0517406e680b2d00c99ff0b3fbbe7f47cfe5f9fac73f3de7e12cfbc59f7433ee267c7acf8299f0473de367bb7cf62b9eb133d21e7a04cf3eb9e72f3ce4679c5cf241 64))
(merge (blockGood 0xa604f4b91e96ead2cc1a58ff4afbe95acd2b1da55ff4a98e94fbd2991a526f4a4969438d286ba4fdb49e0692fad25bfa4a8f491d69207d23f7a47b348eee91c2d2379a45a3488d690b1d215da421f483c69054d2055a3dcf479768f19d1e15a3b3b472b68de4d1bc3a353b464be8c67d1821a2ffb45fae8befd17a9a2d7345ace8b23d160ba2b57455a68a99d14bba292f452168a12d13a7 64)
(blockGood 0xa985f52edea5d5d4b7ba96a352bf6a530d4905a91b752296a3ddd479da8e8751c7ea38cd4683a8cd751996a2ded4545a873750df6a1acd41a3a820f50406a056d40a7a7e134fabe9f36d3db9a7abf4f15e9e10d3c15a77774ed3e9d98d3b13a731b4e3c69c2ad381fa6fd34dac69b2ed35fda6b8f4d6be9a9bd3441a68474cf0e99d8d3339a66674cc56995ad3267a635b4c27e984cd3069 64)))
(merge (merge (blockGood 0xad31b5a5d6b48ad68e5ad0c35a10eb3e8d66e7acdc35998eb2cbd655bac9f759376b1ead637bac67358926b118d6195ac2b3583feb067d60a5ac05b57ed6afc2d5f49abe0f579aeaf1dd5e35aba7f57426ae54d5c37ab83356cbead82d5a3fab38356586ac47d579faae6755b66aae2d5571aa9b755356aa49d53cdaa78354726a8b7d511baa21f5428ea7b8d4e7ba9c8b53796a6e3d4d79 64)
(blockGood 0xb1b1b633f6c678d8c5bb18576307ec5d6d8aa5b144f6271ec4c8d8931b111361e36c360d866db0c87617d6c2f7d85d7b0b1f61296c234d8445b05f7607e6c0c9d80cdaffaf5fe0ebfafd7e87afc5b5f226be1dd7c35af73f5ee06bd81d7af1af5d75e84ebcfdd7989af2175e356bc64d788daee4b5d34eba1bd7095adf275bd2eb77ed6e7fad9ab5b2f6b610d6b79ad5af5aa9eb54dd69e7 64))
(merge (blockGood 0xb5f076bbe6d776daebdb5b8f6b3bed66bdab75b55fb6ab66d4e8da8b7b50d369c4ed362da611b4b576964ed2c6da51bb472b68b26d146da22db43e3685fed09eda0e9b4143678aecf06d9d95b39db6733ece52d9c69b377766c7eccfcd9969b32bb66516cc3cd97a1b2efb65b56cb2ed9657b2adb652cec9f0d939fb26c764baec948d918fb226b6424ec831d903fb207363a6ec72fd8da5 64)
(blockGood 0xba3837468ee8b3dd125ba12b73da6e712dcdcbb983772d3ee559dca95b945372816e4e7dc9abb91bf721fee35bdc687b8cc77189ee28cdc4d7b89737126ee235dc3f3b86df70d46e154dc27fb8457707bee0e8dc153b82777048edfecdbf37b7d1f6f4fede57dbca3b777f6ed1edcf8db9c1b73476e1dedc0bdb7ffb6f3f6d93edab5db3fdb66636c70ed8c3db163b61236c0f6d7f1dafc5 64)))))
(merge (merge (merge (merge (blockGood 0xbe37f7c6e6f876df0b7be0df7bd86f72cdedbdbda4f7b456f62adeb71bd68f7ac46f53ddea03bd3bf7a5b6f441de859bd01779ffef2d3de445bc85b78f36f1b6de27dbc333785eef063ddfe9bbe6b77b86ef40dde63bbbb376f6eede7ddb45bb5d776aa6ed45dd9b9bb34376566eca0dd923bb23b761a6ebf8dd7a3bae5775966eabddd52dbaa437534eea4bdd455ba7bb74ca6e92bdd215 64)
(blockGood 0xc203383e6f07bee0eedc1dab83adf0755e0e21c1a9f8344f067ae0c9bc18838308f060be0b4bc14f38277704a6e08f9c107381f7f0320e05e7c079780a1f00f8e0101c014f8011f0014dfff3bff637fdd6ff8adfefdbfdbf7f896feafdfcabbf91b7f206fdd7dfb97bf6c37e8d6fd05df9edbf27f7de86fbcddf6edbed877da96fa92df507be9a37d1defa17df3d5be61f7cc26f92ddf1d7 64))
(merge (blockGood 0xc68638cfd719ace3329c64738c7f718dde3107c602f8bef7174be2e37c5beb8b4bf1619e2ba3c573b8abd71568e2a71c537b8a4b71466e2897c50c389cd71394e26dbc4c738970712b6e254fc492b8917f1205e232dc462b88b67115de2267c44878872f10b5e209fc3fe387a870e6ce1c61c389386c5f0d22e1a27c32e785d170b90e171bc2dbf859570b1be14ffc282b845a70875e1079 64)
(blockGood 0xcaa4b954072a56e5471ca85f9504729c9e52fdca5bf94a2f2906e51b3ca1ff9385f2708e4dffc9bab935a7263ce4b9bc969b92ca72576e4ab7c90bf91fe723d2e4751c8e6791abf231ee45e9c8b979168722c1e44b7c896390ff721e0e4319c8627909df210ee3dafc7b178f53f1e62e3c89c78fb8f0bf1dd8e3babc76eb8ed771d8ae39b9c71ff8df371bdde373dc6ac78d4871a48e3485 64)))
(merge (merge (blockGood 0xcebeb9d5df3ab8e7541cea2f9d2373a07e73d3ce55b9ca2738bde70dfce0279ba373677e6c71cd7f39ae1f35a5e6ac7cd5539a9cf3467e68c9cd0a399f6733e0e67a9cce8799bbf332fe65e7ccbb7996f732c0e654bcc923990df31fde63e3cc77f98daf31a3e6245cc08f980772fabe5f51cbda79769f2ec4e5d59cb9f39730f2d8fe5addcb54396a272c5de57cbcaf37958572ae9e5579 64)
(blockGood 0xd301fa5ed74b5ce962fd2c0ba528f4a12e93add2677a4bff497ce92e7d235fa40a747c0e8f5dd1e07a3b3746fde8defd1b73a35974655e8c8dd185ba2e774583e8a95d14efa26df4487e88f1d118fa1e274367e8603d0b77a16a742cee848fd08bfa0fe74184e82d3d0487a05c74097e80f9d00379fdb73f3be7dabcfb279f4573e7be7bd1cf5039e98f3c9be78fbcf1739da773b27e7607 64))
(merge (blockGood 0xd75a3aea6f5d23eb98dd730fae5a75ca5eb771d6bcbad4c75a53eb47dd67abacdd75918eb153d6187ac11757bfeaf01d5ccbab82f566feac6dd5833aad975558eaa75d5383aa32f543bea853d4f7ba9d77535aea6a9d4b4fa8eef51d1ea325d4627a887750c6ea181d41d7a82ef503cea043d3fbba7f174fd0e9f0bd3bfba768f4e3be9c59d3763a6c6f4d7ee998fd32d7a64474c4ce9827 64)
(blockGood 0xdbc83b78d76dc1edb17db2e7b62e76c3bed85fdaf87b5e376b78ed643dac1bb565769bced31fda4fbb49376911ed1d5da393b4487687eed0c1da117b3e6f6707ecdf7d997fb3197660becb57d9607b2927650cec9bfd919fb22376437ec7f1d8f77b1e176368ec653d89a7b0d7f6191ec30bd856fb0ac76137ec1c7d8383b062f60b6ec143d80b3afe7f5fb4ebf51d7c3faef075dd1ebb0d 64))))
(merge (merge (merge (blockGood 0xe01e3c02a78048eff47dfe5fbfc177eefefcb9df70fbead77d2defa37df44bbe8677cc4ef983df26bbdebf7bb6ef665deaafbcf2f79d9ef371de5abbc9177910ef15bde0d7bbe377742eee07ddb1fbb36f7604eebf1dd72fbac077571eea4ddd3e7ba6f774aeee909dd1bfb9ca77364ee675dcaffb95e77208ee3e1dc7b7b8c3f7184ee2e5dc337b80e7700dee015dc007b7db76f77edeb3 64)
(blockGood 0xe4c9bc8aaf9092f210de41dfc838f8f96f1ecde3957c70e78dfef1ba9e315fc62478c39f1861e2f5bc5e0f8b97f16dbe2bbfc571f8aa4f1483e2847c4f3f89c9f1297e229bc43ff87f5f0edde1ccbc38a78699f0cd9e18dbc30978609f0be9e1677c2a078522f09d9e12e7c256f847df08bfe108fc1abf8351f05d7e0abfc106f81b3f0301e0597c0acf812cf01f9e03c3c05a78093f010f 64))
(merge (blockGood 0xe86afd0d17a157f4273e84cfd08c7a0faf41dde8307d048fa052f4087e801fcfe779fb3f3e71e7b7bcf6979ec3f3d7be7a8bcf0679dc1f3a7be73fbce68f9cc2f3943e703bcdb679b3cf3643e6bbbcd51f9a1ff3403e64fbcc9079914f31ede63c3cc3c79842f2fd1e5eefcbd4f9731f2e5de5c8bcb80f96c5f2c89e580bcaccf958df2a6de5247ca32793aaf2743e4e33c9c079365f2665 64)
(blockGood 0xecb1fd95f7b2bbf6523ec9ffd921fb17df61f3ec1d7d8397b051f608bec09fd804fafd9f5f5febd93d7857aea4f5cb3eb913d714fad96f5af1eb3afd6687ac94f5899eae63d5ba7ab56f55e1eab87d5427aa0ff538fea6e3d4d97a997f5317ea48bd489fa904f5023e9db3d3b4fa74bf4e43e9a3bd32dfa57df4ab9e910bd21b7a3caf4753e8e6bd1be7a337f45bbe8997d105fa1dbf43b1 64)))
(merge (merge (blockGood 0xf0977e128fc224f842bf0827e101fc1d9f82dbf0587e04f7c083f80e3f0107dff6fbf9ff7efdefb43df297be28f7c4bef7fbdeed7bd80f7a71ef3abde67fbcb4f78b5ef0abde13fbbebf76e7eed93dd8cfbaecf7513eea0fdd2cfba3ef736fee4e7dc81fb88bf70d5ee16fdba87b6d8f6d6feda73db46fb62df6c2bed7d3daecfb5c4f6b4ded56fdaa97b48cf68bfed05fda08fb3f9f66c7 64)
(blockGood 0xf462be8bdfd145fa207f4373e82afd025f9ebff3bdbe7757ce75f9c4ff3893e6ecfcdaff9b1df35c3e6617cc4af986bf309be60bfcbfff970ff2d8fe5a2fcafaf9565f278fe4db7c995f92d7f2447e461fc875f90d3f213be3f8fc7c1f8f29f1db7e3557c6a7f8d19f19f7e3077c5f3f8b33f150be290fc506f8971f126be2267c3cbf8791f0ef3e1b77c350f869bf0c83e182fc2f9f85c9 64))
(merge (blockGood 0xf965ff2a4fe4b3fc7e1f8c4bf16cfe261fc421f8543f05bfe018fc00df7f2befbe7df34fbdebf7ba7ef1c7ddfcfbb9ff764feeb7fdd66fb9d7f728fedf7fdbadfb72bf6e03ed6f7dab1fb4e5f6827ecf77d9b5fb329f65e7eca67d8c2fb0d1f6197ebf27d75dfae9df5d23eb957d6a9facdbf5963eb267d631faad7f5567ea3c7d460fa897f50cfe9f2fd3bbfa65df4c4fe9737d24dfa447 64)
(merge (blockGood 0xfded7fbbcff75bfee75fdc07fb68ff6cefeccbfd7b7faa47f51efe92ffd0bbf9ea7f3b3fe72bfccb3f96c7f28dfe49dfc8f3f8f8ff1e8fe269fc413f874ff0d4fe083fbf63f7c57ef5dfde43fbc1bf76cfeecafdc9ffb60ff6affecc0fd77dfaeb3f58e7eaadfd549faa3ff53a7ea4afd44dfa6f7f4bafe948fd255fa47bf4537e8a0fcf43f9e57f3b5fe747fcd81f9ad3f32bfe5eefcb53 64)
(blockGood 0xfffcbffd6fff8fffeddffccbff397fe6fffcc7ff917ff0affd8bffac3ff50ffe9a7fd25ff97fff203fe2b7fc29ff829fef9ffdec7fb57ff685fecabfd8c7fb0cff55ffe9fffd39ffa07ff33dfe60ffc8eff8cfff103fe1d7fc1e7f839fef89 40))))))))

theorem impossible (p x y : ℕ) (a : 5 ≤ p) (b : p < 524288) (c : Nat.Prime p)
    (d : Nat.Prime (1106884-p)) (e : 0 < y) (g : p*(1106884-p) = x^2+y^3) : False := by
  have f : y < 6800 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 3
    have h2 := Nat.mul_le_mul_left p (show 1106884-p ≤ 1106884 by omega)
    have h3 := Nat.mul_le_mul_right 1106884 b
    have h4 : p*(1106884-p) + p*p = p*1106884 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h5 := Nat.mul_le_mul_left (553442-p) (show p ≤ 553442 by omega)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm 553442 p] at h5
    omega
  apply merge (merge lowGood sieve_ok) checked_ok p x y a b c d e f g
  have he := congrArg (fun w : ℕ => w.testBit p) (eq_of_beq cert)
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    b, decide_true, Bool.and_true] at he
  exact he

end FastBitmaskSieve



theorem Conjectures.Cuts.Refuteca9393cec9e5f530e80a663f : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ p ∈ Finset.Ico 5 (N/2), ∃ q x y : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧ p+q = n ∧ 0 < x ∧ 0 < y ∧ p*q = x^2+y^3) := by
  intro h
  obtain ⟨p, hp, q, x, y, pp, pq, hs, _, hy, he⟩ :=
    h 20 (by omega) 1106884 (by change 1048576 ≤ 1106884; omega)
      (by change 1106884 < 2097152; omega) ⟨553442, rfl⟩
  rw [Finset.mem_Ico] at hp
  have hq : q = 1106884-p := by omega
  subst q
  exact FastBitmaskSieve.impossible p x y hp.1 hp.2 pp pq hy he
