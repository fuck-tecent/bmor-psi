import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum.Coefficients
import Conjectures.EmberEdisonNumberTheory.OeisA298826Multiplicativity.Multiplicative

/-
The local series of `a = ζ ∗ ζ ∗ G` at `s = 1`.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct

open Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution
open Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum (a_apply_prime_pow)

/-! ## The archived coefficients at prime powers -/

/-- `a (1) = 1`. -/
theorem a_one_cast : (a 1 : ℝ) = 1 := by
  rw [isMultiplicative_a.map_one]
  simp

/-- For `e ≥ 1`, the coefficient `a (p ^ e)` is `e - 1` at `p = 2` and `1 - e` at an odd
prime `p`. -/
theorem a_prime_pow_succ {p e : ℕ} (hp : p.Prime) :
    a (p ^ (e + 1)) = if p = 2 then (e : ℤ) else -(e : ℤ) := by
  rw [a_apply_prime_pow hp]
  have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
  rw [if_neg hne]
  by_cases h : p = 2
  · rw [if_pos h, if_pos h]
    push_cast
    ring
  · rw [if_neg h, if_neg h]
    push_cast
    ring

/-- The cast of `a (p ^ (e + 1))` to `ℝ`. -/
theorem a_prime_pow_succ_cast {p e : ℕ} (hp : p.Prime) :
    (a (p ^ (e + 1)) : ℝ) = if p = 2 then (e : ℝ) else -(e : ℝ) := by
  rw [a_prime_pow_succ hp]
  by_cases h : p = 2 <;> simp [h]

/-! ## A geometric series with a linear factor -/

/-- For `0 ≤ x < 1`, the series `∑' e, e · x ^ e` converges to `x / (1 - x) ^ 2`. -/
theorem hasSum_nat_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun e : ℕ ↦ (e : ℝ) * x ^ e) (x / (1 - x) ^ 2) := by
  have hne : 1 - x ≠ 0 := by linarith
  have hg : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
  have hmul : Summable (fun q : ℕ × ℕ ↦ x ^ q.1 * x ^ q.2) :=
    Summable.mul_of_nonneg hg.summable hg.summable (fun n ↦ pow_nonneg hx0 n)
      (fun n ↦ pow_nonneg hx0 n)
  have hrange : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k)) :=
    summable_sum_mul_range_of_summable_mul (f := fun k : ℕ ↦ x ^ k) (g := fun k : ℕ ↦ x ^ k) hmul
  have hterm : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k)) =
      ((n + 1 : ℕ) : ℝ) * x ^ n := by
    intro n
    have h1 : (∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k)) =
        ∑ _k ∈ Finset.range (n + 1), x ^ n := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) :=
    hrange.congr (fun n ↦ hterm n)
  have htsum : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) =
      (∑' n : ℕ, x ^ n) * (∑' n : ℕ, x ^ n) := by
    calc
      _ = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k) :=
        tsum_congr (fun n ↦ (hterm n).symm)
      _ = _ := (Summable.tsum_mul_tsum_eq_tsum_sum_range
        (f := fun n : ℕ ↦ x ^ n) (g := fun n : ℕ ↦ x ^ n)
        hg.summable hg.summable hmul).symm
  have hv : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) = ((1 - x) ^ 2)⁻¹ := by
    rw [htsum, hg.tsum_eq, ← mul_inv, ← pow_two]
  have h1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
    rw [← hv]
    exact hS.hasSum
  have h := h1.sub hg
  have hfun : (fun e : ℕ ↦ ((e + 1 : ℕ) : ℝ) * x ^ e - x ^ e) =
      fun e : ℕ ↦ (e : ℝ) * x ^ e := by
    ext e
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hval : ((1 - x) ^ 2)⁻¹ - (1 - x)⁻¹ = x / (1 - x) ^ 2 := by
    calc ((1 - x) ^ 2)⁻¹ - (1 - x)⁻¹
        = 1 / (1 - x) ^ 2 - 1 / (1 - x) := by rw [inv_eq_one_div, inv_eq_one_div]
      _ = 1 / (1 - x) ^ 2 - (1 - x) / (1 - x) ^ 2 := by
          have hstep : 1 / (1 - x) = (1 - x) / (1 - x) ^ 2 := by
            rw [div_eq_div_iff hne (pow_ne_zero 2 hne)]
            ring
          rw [hstep]
      _ = (1 - (1 - x)) / (1 - x) ^ 2 := by rw [← sub_div]
      _ = x / (1 - x) ^ 2 := by ring
  rwa [hfun, hval] at h

/-- For `0 ≤ x < 1`, the series `∑' e, e · x ^ (e + 1)` converges to `x * (x / (1 - x) ^ 2)`. -/
theorem hasSum_nat_mul_pow_succ {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun e : ℕ ↦ (e : ℝ) * x ^ (e + 1)) (x * (x / (1 - x) ^ 2)) := by
  have h := (hasSum_nat_mul_pow hx0 hx1).mul_left x
  have hfun : (fun e : ℕ ↦ x * ((e : ℝ) * x ^ e)) = fun e : ℕ ↦ (e : ℝ) * x ^ (e + 1) := by
    ext e
    rw [pow_succ']
    ring
  rwa [hfun] at h

/-! ## The local series -/

/-- The local series of `a` at `s = 1`: for every prime `p`,
`∑' e, a (p ^ e) / p ^ e = 2` when `p = 2` and `1 - 1 / (p - 1) ^ 2` for an odd prime. -/
theorem tsum_a_prime_pow {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, (a (p ^ e) : ℝ) / (p : ℝ) ^ e) =
      if p = 2 then 2 else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hx0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hx1 : (p : ℝ)⁻¹ < 1 := by
    calc (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      _ < 1 := by norm_num
  have hshift : HasSum (fun e : ℕ ↦ (a (p ^ (e + 1)) : ℝ) / (p : ℝ) ^ (e + 1))
      ((if p = 2 then (1 : ℝ) else -1) *
        ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) ^ 2))) := by
    have hfun : (fun e : ℕ ↦ (a (p ^ (e + 1)) : ℝ) / (p : ℝ) ^ (e + 1)) =
        fun e : ℕ ↦ (if p = 2 then (1 : ℝ) else -1) *
          ((e : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) := by
      ext e
      rw [a_prime_pow_succ_cast hp, div_eq_mul_inv, inv_pow]
      by_cases h : p = 2 <;> simp [h] <;> ring
    rw [hfun]
    exact (hasSum_nat_mul_pow_succ hx0 hx1).mul_left (if p = 2 then (1 : ℝ) else -1)
  have hf0 : (a (p ^ 0) : ℝ) / (p : ℝ) ^ 0 = 1 := by
    rw [pow_zero, pow_zero, div_one, a_one_cast]
  have hA : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
    rw [sub_div, div_self hp0, one_div]
  have hx_val : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) ^ 2) =
      1 / ((p : ℝ) - 1) ^ 2 := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hA, div_pow]
    field_simp [hp0, hp1] <;> ring
  have htsum : (∑' e : ℕ, (a (p ^ e) : ℝ) / (p : ℝ) ^ e) =
      (a (p ^ 0) : ℝ) / (p : ℝ) ^ 0 + ∑' e : ℕ, (a (p ^ (e + 1)) : ℝ) / (p : ℝ) ^ (e + 1) :=
    tsum_eq_zero_add' (f := fun e : ℕ ↦ (a (p ^ e) : ℝ) / (p : ℝ) ^ e) hshift.summable
  rw [htsum, hf0, hshift.tsum_eq, hx_val]
  by_cases h : p = 2
  · rw [if_pos h, if_pos h, h]
    norm_num
  · rw [if_neg h, if_neg h]
    ring

/-- The local series of `a` at `s = 1` at an odd prime `p`. -/
theorem tsum_a_prime_pow_of_ne_two {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    (∑' e : ℕ, (a (p ^ e) : ℝ) / (p : ℝ) ^ e) = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [tsum_a_prime_pow hp, if_neg h]

set_option maxHeartbeats 1000000 in
/-- The absolute local series of `a` at `s = 1`: for every prime `p`,
`∑' e, |a (p ^ e)| / p ^ e = 1 + 1 / (p - 1) ^ 2`. -/
theorem hasSum_abs_a_prime_pow {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ ↦ |(a (p ^ e) : ℝ)| / (p : ℝ) ^ e) (1 + 1 / ((p : ℝ) - 1) ^ 2) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hx0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hx1 : (p : ℝ)⁻¹ < 1 := by
    calc (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      _ < 1 := by norm_num
  have hshift : HasSum (fun e : ℕ ↦ |(a (p ^ (e + 1)) : ℝ)| / (p : ℝ) ^ (e + 1))
      ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) ^ 2)) := by
    have hfun : (fun e : ℕ ↦ |(a (p ^ (e + 1)) : ℝ)| / (p : ℝ) ^ (e + 1)) =
        fun e : ℕ ↦ (e : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1) := by
      ext e
      rw [a_prime_pow_succ_cast hp, div_eq_mul_inv, inv_pow]
      by_cases h : p = 2
      · rw [if_pos h, abs_of_nonneg (Nat.cast_nonneg e)]
      · rw [if_neg h, abs_neg, abs_of_nonneg (Nat.cast_nonneg e)]
    rw [hfun]
    exact hasSum_nat_mul_pow_succ hx0 hx1
  have hf0 : |(a (p ^ 0) : ℝ)| / (p : ℝ) ^ 0 = 1 := by
    rw [pow_zero, pow_zero, div_one, a_one_cast, abs_one]
  have hA : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
    rw [sub_div, div_self hp0, one_div]
  have hx_val : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) ^ 2) =
      1 / ((p : ℝ) - 1) ^ 2 := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hA, div_pow]
    field_simp [hp0, hp1] <;> ring
  rw [hx_val] at hshift
  have h := (hasSum_nat_add_iff (f := fun e : ℕ ↦
    |(a (p ^ e) : ℝ)| / (p : ℝ) ^ e) 1).mp hshift
  simpa only [Finset.sum_range_one, hf0, add_comm] using h

end Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct
