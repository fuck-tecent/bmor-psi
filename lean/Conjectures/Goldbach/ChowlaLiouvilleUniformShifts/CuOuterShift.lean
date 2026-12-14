import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Endpoint facts for the outer divisor split. The elementary bound for
the Liouville function follows the Goldbach-Proofs contributors in
ChowlaTypicalLiouvilleCancellation.
-/

open Finset ArithmeticFunction
open scoped Classical
noncomputable section
namespace CU.Outer

lemma shift (N D : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Icc 1 N).filter P, (liouville n : ℝ) * (liouville (n + D) : ℝ)) =
    ∑ x ∈ (Ioo 0 (N + D + 1)).filter (fun x => P (x - D) ∧ (false = true → ¬ P x)),
      (liouville x : ℝ) * (liouville (x - D) : ℝ) := by
  let S := (Ioo 0 (N + D + 1)).filter (fun x => P (x - D) ∧ (false = true → ¬ P x))
  trans ∑ x ∈ S.filter (fun x => D < x), (liouville x : ℝ) * (liouville (x - D) : ℝ)
  · refine Finset.sum_nbij' (fun n => n + D) (fun x => x - D) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩,
        by simpa using hp, by simp⟩, by omega⟩
    · intro x hx
      obtain ⟨hx,hxd⟩ := mem_filter.mp hx
      obtain ⟨hx,hp,_⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hp⟩
    · intro n _
      exact Nat.add_sub_cancel n D
    · intro x hx
      exact Nat.sub_add_cancel (mem_filter.mp hx).2.le
    · intro n _
      rw [Nat.add_sub_cancel, mul_comm]
  · refine Finset.sum_subset (filter_subset _ _) ?_
    intro x hx hnx
    have hxd : x ≤ D := le_of_not_gt fun h => hnx (mem_filter.mpr ⟨hx,h⟩)
    simp [Nat.sub_eq_zero_of_le hxd]

private lemma abs_liouville (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]; simp

lemma abs_product_sum (S : Finset ℕ) (f g : ℕ → ℕ) :
    |∑ n ∈ S, (liouville (f n) : ℝ) * (liouville (g n) : ℝ)| ≤ (S.card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ n ∈ S, |(liouville (f n) : ℝ) * (liouville (g n) : ℝ)|)
      ≤ ∑ _n ∈ S, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_liouville _)).trans (abs_liouville _)
    _ = (S.card : ℝ) := by simp

lemma enlarge {N D : ℕ} (hD : 1 ≤ D) (hu : D ≤ N) :
    ∃ H : ℕ, N + D < H ∧ H ≤ 4 * N ∧ D ∣ H := by
  let T := N + D
  refine ⟨(T / D + 1) * D, ?_, ?_, dvd_mul_left _ _⟩
  · exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (T / D))
  · rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self T D
    unfold T at *
    omega

lemma scaled {H T D g : ℕ} (hT : T < H) (hD : D ∣ H)
    (hg : g ∈ D.divisors) : T / g + 1 ≤ H / g := by
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  have hgH : g ∣ H := dvd_trans (Nat.mem_divisors.mp hg).1 hD
  exact (Nat.div_lt_iff_lt_mul hg0).mpr ((Nat.div_mul_cancel hgH).symm ▸ hT)

lemma lower {H T g : ℕ} (hh : H ≤ 4 * T) (hg : 0 < g) {Y : ℝ}
    (hcut : 4 * (g:ℝ) ≤ Real.exp Y) :
    (H : ℝ) * Real.exp (-Y) ≤ ((T / g + 1 : ℕ) : ℝ) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hdiv : T < (T / g + 1) * g :=
    (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)
  calc (H:ℝ)
      ≤ 4 * (((T / g + 1 : ℕ) : ℝ) * (g:ℝ))  := by
        exact_mod_cast hh.trans (Nat.mul_le_mul_left 4 hdiv.le)
    _ = ((T / g + 1 : ℕ) : ℝ) * (4 * (g:ℝ)) := by ring
    _ ≤ ((T / g + 1 : ℕ) : ℝ) * Real.exp Y := mul_le_mul_of_nonneg_left hcut (by positivity)

end CU.Outer
