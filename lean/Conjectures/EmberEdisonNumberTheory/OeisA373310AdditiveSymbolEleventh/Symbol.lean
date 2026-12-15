import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Coefficient calculation for the additive symbol of OEIS A373310.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A273958_A376230_A373310_A027876.md
-/

open PowerSeries

namespace OEIS.A373310.Symbol

/-- Over `F₂`, squaring a power series is `expand 2`. -/
lemma sq_eq_expand (f : (ZMod 2)⟦X⟧) : f ^ 2 = expand 2 two_ne_zero f := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : ∀ (p : ℕ) (hp : p ≠ 0), p = Fintype.card (ZMod 2) → f ^ p = expand p hp f := by
    intro p hp hpc
    subst p
    exact (FiniteField.PowerSeries.expand_card f).symm
  exact h 2 two_ne_zero (ZMod.card 2).symm

/-- Coefficients of a square over `F₂`. -/
lemma coeff_sq (f : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  rw [sq_eq_expand, coeff_expand]

/-- In `F₂`, `x + x = 0`. -/
lemma add_self_eq_zero (x : ZMod 2) : x + x = 0 :=
  eq_neg_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two x).symm

/-- In `F₂`, `x + y = 0` forces `x = y`. -/
lemma eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h' : x = -y := eq_neg_iff_add_eq_zero.mpr h
  rwa [ZMod.neg_eq_self_mod_two] at h'

/-- In `F₂`, `z = x + y` gives `x = y + z`. -/
lemma eq_add_of_eq_add {x y z : ZMod 2} (h : z = x + y) : x = y + z := by
  apply eq_of_add_eq_zero
  rw [← add_assoc, h, add_self_eq_zero]

/-- The indicators at `1` and `3` add up to the indicator of `n = 1 ∨ n = 3`. -/
lemma indicator_one_three (n : ℕ) :
    (if n = 1 then (1 : ZMod 2) else 0) + (if n = 3 then 1 else 0) =
      if n = 1 ∨ n = 3 then 1 else 0 := by
  by_cases h1 : n = 1
  · have h3 : n ≠ 3 := by omega
    simp [h1, h3]
  · by_cases h3 : n = 3
    · simp [h1, h3]
    · simp [h1, h3]

/-- The equation `b ^ 2 + b = X + X ^ 3` read coefficient by coefficient. -/
lemma coeff_sq_add_eq (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) (n : ℕ) :
    coeff n (b ^ 2) + coeff n b = (if n = 1 then 1 else 0) + (if n = 3 then 1 else 0) := by
  have h : coeff n (b ^ 2 + b) = coeff n (X + X ^ 3) := congrArg (coeff n) heq
  rw [map_add, map_add, coeff_X, coeff_X_pow] at h
  exact h

/-- Odd coefficients of `b`: the indicator of `n = 1` or `n = 3`. -/
lemma coeff_b_odd (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) {n : ℕ} (hn : Odd n) :
    coeff n b = if n = 1 ∨ n = 3 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hnd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨m, hm⟩; omega
  have h := coeff_sq_add_eq b heq (2 * k + 1)
  rw [coeff_sq, if_neg hnd, zero_add, indicator_one_three] at h
  exact h

/-- Even coefficients of `b`: `b.coeff (2 * n) = b.coeff n`. -/
lemma coeff_b_even (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) (n : ℕ) :
    coeff (2 * n) b = coeff n b := by
  have hdvd : 2 ∣ 2 * n := ⟨n, rfl⟩
  have hdiv : (2 * n) / 2 = n := by omega
  have h1 : ¬ (2 * n = 1) := by omega
  have h3 : ¬ (2 * n = 3) := by omega
  have h := coeff_sq_add_eq b heq (2 * n)
  rw [coeff_sq, if_pos hdvd, hdiv, if_neg h1, if_neg h3, add_zero] at h
  exact (eq_of_add_eq_zero h).symm

/-- The relation `b = a * (1 + X)` gives `a` from `b` by one-step differences. -/
lemma coeff_a_succ (a b : (ZMod 2)⟦X⟧) (hb : b = a * (1 + X)) (j : ℕ) :
    coeff (j + 1) a = coeff j a + coeff (j + 1) b := by
  have h : coeff (j + 1) b = coeff (j + 1) a + coeff j a := by
    have h' : coeff (j + 1) b = coeff (j + 1) (a * (1 + X)) := congrArg (coeff (j + 1)) hb
    rw [mul_add, mul_one, map_add, coeff_succ_mul_X] at h'
    exact h'
  exact eq_add_of_eq_add h

/-- `b.coeff 1 = 1`. -/
lemma coeff_b_one (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) : coeff 1 b = 1 := by
  simpa using coeff_b_odd b heq (n := 1) ⟨0, rfl⟩

/-- `b.coeff 3 = 1`. -/
lemma coeff_b_three (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) : coeff 3 b = 1 := by
  simpa using coeff_b_odd b heq (n := 3) ⟨1, rfl⟩

/-- `b.coeff n = 0` for odd `n` other than `1` and `3`. -/
lemma coeff_b_odd_ne (b : (ZMod 2)⟦X⟧) (heq : b ^ 2 + b = X + X ^ 3) {n : ℕ} (hn : Odd n)
    (h1 : n ≠ 1) (h3 : n ≠ 3) : coeff n b = 0 := by
  simp [coeff_b_odd b heq hn, h1, h3]

/-- Main statement: a symbol `a` with constant coefficient `1` whose `b = a * (1 + X)` satisfies
`b ^ 2 + b = X + X ^ 3` has eleventh coefficient `1`. -/
theorem coeff_eleven (a b : (ZMod 2)⟦X⟧) (ha : constantCoeff a = 1)
    (hb : b = a * (1 + X)) (heq : b ^ 2 + b = X + X ^ 3) : coeff 11 a = 1 := by
  have a0 : coeff 0 a = 1 := by rw [coeff_zero_eq_constantCoeff_apply, ha]
  have b1 : coeff 1 b = 1 := coeff_b_one b heq
  have b2 : coeff 2 b = coeff 1 b := coeff_b_even b heq 1
  have b3 : coeff 3 b = 1 := coeff_b_three b heq
  have b4 : coeff 4 b = coeff 2 b := coeff_b_even b heq 2
  have b5 : coeff 5 b = 0 :=
    coeff_b_odd_ne b heq (n := 5) ⟨2, rfl⟩ (by omega) (by omega)
  have b6 : coeff 6 b = coeff 3 b := coeff_b_even b heq 3
  have b7 : coeff 7 b = 0 :=
    coeff_b_odd_ne b heq (n := 7) ⟨3, rfl⟩ (by omega) (by omega)
  have b8 : coeff 8 b = coeff 4 b := coeff_b_even b heq 4
  have b9 : coeff 9 b = 0 :=
    coeff_b_odd_ne b heq (n := 9) ⟨4, rfl⟩ (by omega) (by omega)
  have b10 : coeff 10 b = coeff 5 b := coeff_b_even b heq 5
  have b11 : coeff 11 b = 0 :=
    coeff_b_odd_ne b heq (n := 11) ⟨5, rfl⟩ (by omega) (by omega)
  have s0 : coeff 1 a = coeff 0 a + coeff 1 b := coeff_a_succ a b hb 0
  have s1 : coeff 2 a = coeff 1 a + coeff 2 b := coeff_a_succ a b hb 1
  have s2 : coeff 3 a = coeff 2 a + coeff 3 b := coeff_a_succ a b hb 2
  have s3 : coeff 4 a = coeff 3 a + coeff 4 b := coeff_a_succ a b hb 3
  have s4 : coeff 5 a = coeff 4 a + coeff 5 b := coeff_a_succ a b hb 4
  have s5 : coeff 6 a = coeff 5 a + coeff 6 b := coeff_a_succ a b hb 5
  have s6 : coeff 7 a = coeff 6 a + coeff 7 b := coeff_a_succ a b hb 6
  have s7 : coeff 8 a = coeff 7 a + coeff 8 b := coeff_a_succ a b hb 7
  have s8 : coeff 9 a = coeff 8 a + coeff 9 b := coeff_a_succ a b hb 8
  have s9 : coeff 10 a = coeff 9 a + coeff 10 b := coeff_a_succ a b hb 9
  have s10 : coeff 11 a = coeff 10 a + coeff 11 b := coeff_a_succ a b hb 10
  have a1 : coeff 1 a = 0 := by simp only [s0, a0, b1, add_self_eq_zero, zero_add, add_zero]
  have a2 : coeff 2 a = 1 := by
    simp only [s1, a1, b2, b1, add_self_eq_zero, zero_add, add_zero]
  have a3 : coeff 3 a = 0 := by simp only [s2, a2, b3, add_self_eq_zero, zero_add, add_zero]
  have a4 : coeff 4 a = 1 := by
    simp only [s3, a3, b4, b2, b1, add_self_eq_zero, zero_add, add_zero]
  have a5 : coeff 5 a = 1 := by simp only [s4, a4, b5, add_self_eq_zero, zero_add, add_zero]
  have a6 : coeff 6 a = 0 := by
    simp only [s5, a5, b6, b3, add_self_eq_zero, zero_add, add_zero]
  have a7 : coeff 7 a = 0 := by simp only [s6, a6, b7, add_self_eq_zero, zero_add, add_zero]
  have a8 : coeff 8 a = 1 := by
    simp only [s7, a7, b8, b4, b2, b1, add_self_eq_zero, zero_add, add_zero]
  have a9 : coeff 9 a = 1 := by simp only [s8, a8, b9, add_self_eq_zero, zero_add, add_zero]
  have a10 : coeff 10 a = 1 := by
    simp only [s9, a9, b10, b5, add_self_eq_zero, zero_add, add_zero]
  have a11 : coeff 11 a = 1 := by
    simp only [s10, a10, b11, add_self_eq_zero, zero_add, add_zero]
  exact a11

/-- The same statement with `b` written as `a * (1 + X)`. -/
theorem coeff_eleven_of_mul (a : (ZMod 2)⟦X⟧) (ha : constantCoeff a = 1)
    (heq : (a * (1 + X)) ^ 2 + a * (1 + X) = X + X ^ 3) : coeff 11 a = 1 :=
  coeff_eleven a (a * (1 + X)) ha rfl heq

end OEIS.A373310.Symbol
