import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

private lemma richert_point (n r : ℕ) (y : ℝ)
    (hy : 2 ≤ y) (hn : 2 ≤ n) (hs : Squarefree n) (hb : (n : ℝ) < y ^ r)
    (hc : r < n.primeFactors.card) :
    1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
      (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
  classical
  have hypos : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : ∀ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have hsum : (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) = Real.log (n : ℝ) := by
    rw [← Real.log_prod hp0, hprod]
  have hfull : (∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y)) =
      (n.primeFactors.card : ℝ) - Real.log (n : ℝ) / Real.log y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, hsum]
  have htrunc : (∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y)) ≤
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
        (1 - Real.log (p : ℝ) / Real.log y) := by
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
    intro p hp hnot
    have hpy : y ≤ (p : ℝ) := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hp, lt_of_not_ge h⟩)
    have hplog : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log hypos hpy
    have hdiv : 1 ≤ Real.log (p : ℝ) / Real.log y := by
      apply (le_div_iff₀ hlog).mpr
      simpa only [one_mul] using hplog
    linarith
  have hbound : Real.log (n : ℝ) / Real.log y < (r : ℝ) := by
    apply (div_lt_iff₀ hlog).mpr
    have h := Real.log_lt_log hnpos hb
    rwa [Real.log_pow] at h
  have hcard : (r : ℝ) + 1 ≤ (n.primeFactors.card : ℝ) := by
    exact_mod_cast (show r + 1 ≤ n.primeFactors.card by omega)
  rw [hfull] at htrunc
  linarith

theorem Conjectures.Goldbach.ExploreRichertWeightedSumToPrLowerBound : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (r : ℕ) (y : ℝ),
  1 ≤ r → 2 ≤ y →
  (∀ n ∈ A, 2 ≤ n ∧ Squarefree n ∧ (n : ℝ) < y ^ r) →
  (∑ n ∈ A,
    (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
      (1 - Real.log (p : ℝ) / Real.log y))) ≤
    ((A.filter (fun n : ℕ => n.primeFactors.card ≤ r)).card : ℝ)) := by
  classical
  intro A r y hr hy hA
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hc : n.primeFactors.card ≤ r
  · rw [if_pos hc]
    have hnonneg : 0 ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
        (1 - Real.log (p : ℝ) / Real.log y) := by
      apply Finset.sum_nonneg
      intro p hp
      obtain ⟨hpn, hpy⟩ := Finset.mem_filter.mp hp
      have hp0 : 0 < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hpn).pos
      have hplog : Real.log (p : ℝ) < Real.log y := Real.log_lt_log hp0 hpy
      have hdiv : Real.log (p : ℝ) / Real.log y ≤ 1 := by
        apply (div_le_iff₀ hlog).mpr
        simpa only [one_mul] using hplog.le
      linarith
    linarith
  · rw [if_neg hc]
    obtain ⟨hn2, hs, hb⟩ := hA n hn
    exact richert_point n r y hy hn2 hs hb (Nat.lt_of_not_ge hc)
