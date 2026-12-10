import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.AlpogeWangPrimeBoxPrefixSquareRootBudgetProof

private lemma harmonic_le_one_add_log :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hlog
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hdiv : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((1 : ℝ) / ((m : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    push_cast
    linarith

private lemma sqrt_div_le_div_sqrt_mul_inv (X Z v : ℕ) (hX : 0 < X) (hZ : 0 < Z) (hv : 0 < v)
    (hZv : Z * v ≤ X) :
    Real.sqrt ((X : ℝ) / (v : ℝ)) ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / (v : ℝ)) := by
  have hXr : (0 : ℝ) < (X : ℝ) := by positivity
  have hZr : (0 : ℝ) < (Z : ℝ) := by positivity
  have hvr : (0 : ℝ) < (v : ℝ) := by positivity
  have hZv_r : (Z : ℝ) * (v : ℝ) ≤ (X : ℝ) := by exact_mod_cast hZv
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hZr)]
  have hrhs : (X : ℝ) ^ 2 / (Z : ℝ) * (1 / (v : ℝ) ^ 2) = (X : ℝ) ^ 2 / ((Z : ℝ) * (v : ℝ) ^ 2) := by
    ring
  rw [hrhs, div_le_div_iff₀ hvr (by positivity)]
  nlinarith [mul_pos hXr hvr]

end Conjectures.Goldbach.AlpogeWangPrimeBoxPrefixSquareRootBudgetProof

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxPrefixSquareRootBudget : (by
  classical
  exact
    ∀ (k X Z : ℕ) (T : Finset (Fin k → ℕ)), 0 < X → 0 < Z →
      (∀ p ∈ T, (∀ j, 1 ≤ p j ∧ p j ≤ X) ∧ Z*(∏ j, p j) ≤ X) →
      (∑ p ∈ T, Real.sqrt ((X : ℝ)/((∏ j, p j : ℕ) : ℝ))) ≤
        (X : ℝ)/Real.sqrt (Z : ℝ) * (1+Real.log (X : ℝ))^k) := by
  classical
  intro k X Z T hX hZ hT
  have hpoint :
      (∑ p ∈ T, Real.sqrt ((X : ℝ) / ((∏ j, p j : ℕ) : ℝ))) ≤
        ∑ p ∈ T, (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / ((∏ j, p j : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    have hp_info := hT p hp
    have hv_pos : 0 < ∏ j : Fin k, p j := by
      refine Finset.prod_pos ?_
      intro j _
      exact Nat.pos_of_ne_zero (by have := (hp_info.1 j).1; omega)
    exact Conjectures.Goldbach.AlpogeWangPrimeBoxPrefixSquareRootBudgetProof.sqrt_div_le_div_sqrt_mul_inv
      X Z (∏ j, p j) hX hZ hv_pos hp_info.2
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X) := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_Icc.mpr ((hT p hp).1 j)
  have hsum_inv :
      (∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ)) ≤
        (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
    calc
      (∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ))
          = ∑ p ∈ T, ∏ j : Fin k, (1 : ℝ) / (p j : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
            simp only [one_div]
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X),
            ∏ j : Fin k, (1 : ℝ) / (p j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro p _ _
            refine Finset.prod_nonneg ?_
            intro j _
            positivity
      _ = (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
            rw [Finset.sum_pow']
  have hharm :
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (X : ℝ) :=
    Conjectures.Goldbach.AlpogeWangPrimeBoxPrefixSquareRootBudgetProof.harmonic_le_one_add_log X hX
  have hharm_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_nonneg ?_
    intro n _
    positivity
  have hpow :
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k ≤ (1 + Real.log (X : ℝ)) ^ k :=
    pow_le_pow_left₀ hharm_nonneg hharm k
  calc
    (∑ p ∈ T, Real.sqrt ((X : ℝ) / ((∏ j, p j : ℕ) : ℝ)))
        ≤ ∑ p ∈ T, (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / ((∏ j, p j : ℕ) : ℝ)) := hpoint
    _ = (X : ℝ) / Real.sqrt (Z : ℝ) * ∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
          exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (1 + Real.log (X : ℝ)) ^ k := by
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
