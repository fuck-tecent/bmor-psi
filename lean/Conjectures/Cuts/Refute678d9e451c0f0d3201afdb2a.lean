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
  (repMask d ((B / d).log2 + 1)) <<< (2 * d)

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
  (repMask d ((B / d).log2 + 1)) <<< (M % d)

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
  | d :: ds =>
    if 2 ≤ d ∧ d ≤ 1450 then
      (compRow 540000 d ||| shiftCompRow 540000 2092192 d) ||| sieve ds
    else sieve ds

def good (x : ℕ) := x < 2092192 ∧ Nat.Prime x ∧ Nat.Prime (2092192-x)

theorem clearBit {x : ℕ} (hx : x ≤ 540000) (h : good x) (ds : List ℕ) :
    (sieve ds).testBit x = false := by
  induction ds with
  | nil => simp [sieve]
  | cons d ds ih =>
    rw [sieve]
    split
    · rename_i hd
      rw [Nat.testBit_or, Nat.testBit_or, ih]
      have a : (compRow 540000 d).testBit x = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        exact not_prime_of_testBit_compRow hd.1 e h.2.1
      have b : (shiftCompRow 540000 2092192 d).testBit x = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        exact not_prime_sub_of_testBit_shiftCompRow hd.1 (by omega) e h.2.2
      simp [a,b]
    · exact ih

def mask := sieve [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447]
def blocked (m t : ℕ) := (m >>> t) &&& (m <<< t)
def cover (m : ℕ) := (2^8401-1) ||| m ||| blocked m 840 ||| blocked m 3360 ||| blocked m 4200

theorem certificate : cover mask &&& (2^524288-1) = 2^524288-1 := by decide +kernel

theorem free {x t : ℕ} (hx : x + t ≤ 540000)
    (h : good (x+t) ∨ good (x-t)) : (blocked mask t).testBit x = false := by
  rw [blocked, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm t x, Nat.testBit_shiftLeft]
  rcases h with h | h
  · rw [show mask.testBit (x+t) = false from clearBit hx h _]
    simp
  · rw [show mask.testBit (x-t) = false from clearBit (by omega) h _]
    simp

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refute678d9e451c0f0d3201afdb2a : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let A := fun p : ℕ => p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p)
        ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
          ∃ p ∈ Finset.Ico (420*k+1) (N/2), A p ∧
            ∀ r ∈ ({i,j,i+j} : Finset ℕ), A (p+210*r) ∨ A (p-210*r)) := by
  intro H
  have e : Even 2092192 := ⟨1046096, rfl⟩
  obtain ⟨p,hp,hg,hr⟩ := H 20 (by omega) 2092192 (by change 1048576 ≤ 2092192; omega)
    (by change 2092192 < 2097152; omega) e 4 (by simp) 16 (by simp)
  rw [Finset.mem_Ico] at hp
  change 8401 ≤ p ∧ p < 524288 at hp
  have a := free (x := p) (t := 840) (by omega) (hr 4 (by simp))
  have b := free (x := p) (t := 3360) (by omega) (hr 16 (by simp))
  have c := free (x := p) (t := 4200) (by omega) (hr 20 (by simp))
  have d : mask.testBit p = false := clearBit (by omega) hg _
  have z := congrArg (fun w : ℕ => w.testBit p) certificate
  simp only [cover, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    a,b,c,d, hp.2, Nat.not_lt.mpr hp.1, decide_true, decide_false] at z
  contradiction
