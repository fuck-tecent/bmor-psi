import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Local Euler coefficients from the A298826 Dirichlet-series calculation.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors

open Finset

/-! ## The coefficients `b_p(j)` of the local Euler polynomial -/

/-- `b_p(j)`, the coefficients of the local Euler polynomial `B_p` of the prime `p`:
`b_p(0) = 1`, `b_p(1) = -2`, `b_2(2) = 2`, and `b_p(j) = 0` for every other `j`.
Thus `B_p(X) = 1 - 2X` for odd `p` and `B_2(X) = 1 - 2X + 2X²`. -/
def localEulerCoeff (p j : ℕ) : ℤ :=
  if j = 0 then 1
  else if j = 1 then -2
  else if j = 2 then (if p = 2 then 2 else 0)
  else 0

/-- The local Euler polynomial `B_p` of the prime `p`, read as a function of the
exponent. -/
def localEulerPoly (p : ℕ) : ℕ → ℤ := localEulerCoeff p

@[simp] theorem localEulerCoeff_zero (p : ℕ) : localEulerCoeff p 0 = 1 := by
  simp [localEulerCoeff]

@[simp] theorem localEulerCoeff_one (p : ℕ) : localEulerCoeff p 1 = -2 := by
  simp [localEulerCoeff]

@[simp] theorem localEulerCoeff_two (p : ℕ) :
    localEulerCoeff p 2 = if p = 2 then 2 else 0 := by
  simp [localEulerCoeff]

/-- The coefficients of the local Euler polynomial vanish from the third one on. -/
theorem localEulerCoeff_eq_zero_of_three_le (p j : ℕ) (hj : 3 ≤ j) :
    localEulerCoeff p j = 0 := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  simp [localEulerCoeff, h0, h1, h2]

/-! ## The local convolution with the coefficients of `(1 - X)^{-2}` -/

/-- The local convolution `∑_{j=0}^{e} b_p(j) · (e + 1 - j)`, that is the coefficient
of `X^e` in the local factor `B_p(X) / (1 - X)²`.  The multiplier `e + 1 - j` is
formed in `ℤ`; for `j ≤ e` it is the natural number `e + 1 - j`. -/
def localConv (p e : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (e + 1), localEulerCoeff p j * (((e + 1 : ℕ) : ℤ) - j)

/-- The closed form of the local coefficient: `1` for `e = 0`, `e - 1` for `p = 2` and
`e ≥ 1`, and `1 - e` for an odd prime `p` and `e ≥ 1`. -/
def localFactorCoeff (p e : ℕ) : ℤ :=
  if e = 0 then 1
  else if p = 2 then (e : ℤ) - 1
  else 1 - (e : ℤ)

/-- For `e ≥ 2` only the terms `j = 0, 1, 2` of the local convolution survive. -/
theorem localConv_eq_three_terms (p e : ℕ) (he : 2 ≤ e) :
    localConv p e
      = localEulerCoeff p 0 * (((e + 1 : ℕ) : ℤ) - 0)
        + localEulerCoeff p 1 * (((e + 1 : ℕ) : ℤ) - 1)
        + localEulerCoeff p 2 * (((e + 1 : ℕ) : ℤ) - 2) := by
  unfold localConv
  have hsub : Finset.range 3 ⊆ Finset.range (e + 1) := Finset.range_mono (by omega)
  have hzero : ∀ x ∈ Finset.range (e + 1), x ∉ Finset.range 3 →
      localEulerCoeff p x * (((e + 1 : ℕ) : ℤ) - x) = 0 := by
    intro x hx hx3
    have hx3' : 3 ≤ x := by
      simp only [Finset.mem_range] at hx hx3
      omega
    rw [localEulerCoeff_eq_zero_of_three_le p x hx3']
    simp
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- The local convolution at `e = 0` is `1`. -/
theorem localConv_eq_one_of_zero (p : ℕ) : localConv p 0 = 1 := by
  unfold localConv
  rw [Finset.sum_range_one]
  simp only [localEulerCoeff_zero]
  norm_num

/-- The local convolution at `e = 1` is `0`. -/
theorem localConv_eq_zero_of_one (p : ℕ) : localConv p 1 = 0 := by
  unfold localConv
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [localEulerCoeff_zero, localEulerCoeff_one]
  norm_num

/-- The local convolution at the prime `2` and `e ≥ 2` is `e - 1`. -/
theorem localConv_two_of_two_le (e : ℕ) (he : 2 ≤ e) :
    localConv 2 e = (e : ℤ) - 1 := by
  rw [localConv_eq_three_terms 2 e he]
  simp [localEulerCoeff]
  ring

/-- The local convolution at an odd prime `p` and `e ≥ 2` is `1 - e`. -/
theorem localConv_odd_of_two_le (p e : ℕ) (he : 2 ≤ e) (hp : p ≠ 2) :
    localConv p e = 1 - (e : ℤ) := by
  rw [localConv_eq_three_terms p e he]
  simp [localEulerCoeff, hp]
  ring

/-- The local convolution at the prime `2` and `e ≥ 1` is `e - 1`. -/
theorem localConv_two_of_pos (e : ℕ) (he : 0 < e) :
    localConv 2 e = (e : ℤ) - 1 := by
  have hcases : e = 1 ∨ 2 ≤ e := by omega
  rcases hcases with rfl | he2
  · rw [localConv_eq_zero_of_one]
    norm_num
  · rw [localConv_two_of_two_le e he2]

/-- The local convolution at an odd prime `p` and `e ≥ 1` is `1 - e`. -/
theorem localConv_odd_of_pos (p e : ℕ) (he : 0 < e) (hp : p ≠ 2) :
    localConv p e = 1 - (e : ℤ) := by
  have hcases : e = 1 ∨ 2 ≤ e := by omega
  rcases hcases with rfl | he2
  · rw [localConv_eq_zero_of_one]
    norm_num
  · rw [localConv_odd_of_two_le p e he2 hp]

/-- The local convolution at a prime `p` and `e ≥ 1`: it is `e - 1` for `p = 2` and
`1 - e` for an odd prime. -/
theorem localConv_prime_of_pos (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    localConv p e = if p = 2 then (e : ℤ) - 1 else 1 - (e : ℤ) := by
  by_cases h : p = 2
  · subst h
    rw [localConv_two_of_pos e he]
    simp
  · rw [localConv_odd_of_pos p e he h]
    simp [h]

/-- The local convolution formula: the coefficient of `X^e` in the local factor
`B_p(X) / (1 - X)²` is `1` for `e = 0`, `e - 1` for `p = 2` and `1 - e` for an odd
prime `p`. -/
theorem localConv_eq_localFactorCoeff (p e : ℕ) :
    localConv p e = localFactorCoeff p e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [localConv_eq_one_of_zero]
    simp [localFactorCoeff]
  · have he0 : e ≠ 0 := by omega
    by_cases hp : p = 2
    · subst hp
      rw [localConv_two_of_pos e he]
      simp [localFactorCoeff, he0]
    · rw [localConv_odd_of_pos p e he hp]
      simp [localFactorCoeff, hp, he0]

/-- The local convolution formula, spelled out: `1` for `e = 0`, `e - 1` for `p = 2`
and `e ≥ 1`, and `1 - e` for an odd prime `p` and `e ≥ 1`. -/
theorem localConv_cases (p e : ℕ) :
    localConv p e = if e = 0 then 1
      else if p = 2 then (e : ℤ) - 1
      else 1 - (e : ℤ) := by
  rw [localConv_eq_localFactorCoeff]
  simp [localFactorCoeff]

end Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors
