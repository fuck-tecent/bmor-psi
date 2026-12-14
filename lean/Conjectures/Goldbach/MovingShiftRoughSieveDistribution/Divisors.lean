import Mathlib

namespace Rough

open Finset

set_option maxRecDepth 4000 in
theorem divisor_bound (K : ℝ) (h : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 0 < d →
      K^d.primeFactors.card ≤ B * (d:ℝ)^(1/240:ℝ) := by
  let n := ⌊K^(240:ℕ)⌋₊ + 1
  refine ⟨K^n, by positivity, ?_⟩
  intro d hd
  let t := d.primeFactors \ range n
  have sub : t ⊆ d.primeFactors := sdiff_subset
  have small : d.primeFactors.card ≤ n + t.card := by
    have c := card_sdiff_add_card d.primeFactors (range n)
    rw [card_range] at c
    have v : d.primeFactors ⊆ d.primeFactors ∪ range n := subset_union_left
    rw [add_comm, show t.card + n = _ from c]
    exact card_le_card v
  have large (r : ℕ) (hr : r ∈ t) : K^(240:ℕ) ≤ (r:ℝ) := by
    have nr : n ≤ r := le_of_not_gt fun e => (mem_sdiff.mp hr).2 (mem_range.mpr e)
    have m : K^(240:ℕ) < (n:ℝ) := by
      rw [show n = ⌊K^(240:ℕ)⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact m.le.trans (Nat.cast_le.mpr nr)
  have div : (∏ r ∈ t, r) ∣ d :=
    (prod_dvd_prod_of_subset t d.primeFactors id sub).trans (Nat.prod_primeFactors_dvd d)
  have pow : (K^t.card)^(240:ℕ) ≤ (d:ℝ) := by
    calc
      _ = ∏ _r ∈ t, K^(240:ℕ) := by rw [prod_const, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ∏ r ∈ t, (r:ℝ) := prod_le_prod₀ (fun _ _ => by positivity) large
      _ ≤ (d:ℝ) := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hd div)
  calc
    _ ≤ K^(n + t.card) := pow_le_pow_right₀ h small
    _ = K^n * K^t.card := pow_add _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
      rw [show (240:ℝ) = (240:ℕ) by norm_num, Real.rpow_natCast]
      exact pow

end Rough
