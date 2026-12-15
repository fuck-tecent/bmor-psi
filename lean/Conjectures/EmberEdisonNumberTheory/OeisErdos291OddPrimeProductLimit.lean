import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291OddPrimeProductLimit : (Filter.Tendsto (fun N : ℕ =>
  ∏ j ∈ Finset.range N, if Nat.Prime (j + 3) then (1 : ℝ) - 1 / (j + 3 : ℕ) else 1)
  Filter.atTop (nhds 0)) := by
  let reciprocal : ℕ → ℝ := fun j =>
    if Nat.Prime (j + 3) then 1 / ((j + 3 : ℕ) : ℝ) else 0
  have hnonneg (j : ℕ) : 0 ≤ reciprocal j := by
    dsimp only [reciprocal]
    split <;> positivity
  have hle (j : ℕ) : reciprocal j ≤ 1 := by
    dsimp only [reciprocal]
    split
    · have hj : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 3)
      exact (div_le_iff₀ (zero_lt_one.trans_le hj)).2 (by simpa only [one_mul] using hj)
    · exact zero_le_one
  have hne : ¬ Summable reciprocal := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_nat_add_iff 3).1
    simpa only [reciprocal, Set.indicator, Set.mem_ofPred_eq] using h
  have hsum : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, reciprocal j)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).1 hne
  have hexp := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum)
  have hproduct : Filter.Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, (1 - reciprocal j))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun N => Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hle j)) _ hexp
    intro N
    calc
      (∏ j ∈ Finset.range N, (1 - reciprocal j))
          ≤ ∏ j ∈ Finset.range N, Real.exp (-reciprocal j) :=
        Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (hle j))
          (fun j _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-(∑ j ∈ Finset.range N, reciprocal j)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
  convert hproduct using 1
  funext N
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [reciprocal]
  split <;> simp_all only [if_true, if_false, sub_zero]
