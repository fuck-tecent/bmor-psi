import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat


namespace Gn49Sieve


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


def cover : List ℕ → ℕ
  | [] => 0
  | a :: l =>
    let d := a % 3000 + 2
    shiftCompRow 2116 7183185 d ||| shiftCompRow 2116 (d * 8000000 - 7183187) d ||| cover l

theorem exclude (p q x : ℕ) (hx : x < 2116) (hp : p + x = 7183185)
    (hq : q = 7183187 + x) (pp : Nat.Prime p) (pq : Nat.Prime q) :
    ∀ l, (cover l).testBit x = true → False := by
  intro l
  induction l with
  | nil => simp [cover]
  | cons a l ih =>
    let d := a % 3000 + 2
    have hd : 2 ≤ d := by unfold d; omega
    have hu : d ≤ 3001 := by unfold d; omega
    simp only [cover, Nat.testBit_or, Bool.or_eq_true]
    rintro ((h | h) | h)
    · have dv := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
      rw [show 7183185 - x = p by omega] at dv
      exact Nat.not_prime_of_dvd_of_lt dv hd (by omega) pp
    · change (shiftCompRow 2116 (d * 8000000 - 7183187) d).testBit x = true at h
      have dv := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
      rw [show d * 8000000 - 7183187 - x = d * 8000000 - q by omega] at dv
      have dq : d ∣ q := (Nat.dvd_sub_iff_right (by omega : q ≤ d * 8000000)
        (dvd_mul_right d 8000000)).mp dv
      exact Nat.not_prime_of_dvd_of_lt dq hd (by omega) pq
    · exact ih h

def factors : List ℕ := [0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 101, 107, 135, 137, 147, 149, 155, 165, 179, 221, 225, 237, 255, 267, 309, 335, 387, 459, 489, 569, 629, 651, 675, 725, 771, 981, 1091, 1121, 1169, 1289, 2009]

theorem full : cover factors &&& ((1 <<< 2116)-1) = (1 <<< 2116)-1 := by exact Eq.refl ((1 <<< 2116)-1)

end Gn49Sieve

open Gn49Sieve



theorem Conjectures.Cuts.Refutec4015e82780b57ed9f60fcdb : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let E := fun p x : ℕ => ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
          4*x*y*z = p*(y*z+x*z+x*y)
        ∃ p ∈ Finset.Ico (n/2-4*k^2) (n/2), ∃ q : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧ p+q = n ∧
          ∃ x ∈ Finset.Icc (q/4+1) (q/4+k), E p x ∧ E q x) := by
  intro h
  obtain ⟨p, hp, q, pp, pq, he, _⟩ := h 23 (by omega) 14366372
    (by change 8388608 ≤ 14366372; omega)
    (by change 14366372 < 16777216; omega) ⟨7183186, rfl⟩
  change p ∈ Finset.Ico 7181070 7183186 at hp
  rw [Finset.mem_Ico] at hp
  let x := 7183185 - p
  have hx : x < 2116 := by unfold x; omega
  apply exclude p q x hx (by unfold x; omega) (by unfold x; omega) pp pq factors
  have hb := congrArg (fun m : ℕ => m.testBit x) full
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, hx, decide_true, Bool.and_true] at hb
  exact hb
