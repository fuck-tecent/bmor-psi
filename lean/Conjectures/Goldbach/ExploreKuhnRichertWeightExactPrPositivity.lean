import Mathlib

theorem Conjectures.Goldbach.ExploreKuhnRichertWeightExactPrPositivity : (letI := Classical.propDecidable;
∀ (n r : ℕ) (y : ℝ),
  2 ≤ n → Squarefree n → 1 ≤ r → 2 ≤ y →
  let w : ℝ := 1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
    (1 - Real.log (p : ℝ) / Real.log y);
  (w ≤ 1 - (n.primeFactors.card : ℝ) + Real.log (n : ℝ) / Real.log y) ∧
  ((n : ℝ) < y ^ r → 0 < w → n.primeFactors.card ≤ r)) := by
  intro n r y hn hsq hr hy w
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) = Real.log (n : ℝ) := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    conv_rhs => rw [← h]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  letI : (a : Prop) → Decidable a := Classical.propDecidable
  have hall : ∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y) =
      (n.primeFactors.card : ℝ) - Real.log (n : ℝ) / Real.log y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div, hlogn]
  have hneg : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < y),
      (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
    refine Finset.sum_nonpos fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hpy : y ≤ (p : ℝ) := not_lt.mp hp.2
    have h1 : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hpy
    have h2 : 1 ≤ Real.log p / Real.log y := by
      rw [le_div_iff₀ hly]
      linarith
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) < y)
    (fun p => 1 - Real.log (p : ℝ) / Real.log y)
  have part1 : w ≤ 1 - (n.primeFactors.card : ℝ) + Real.log (n : ℝ) / Real.log y := by
    simp only [w]
    linarith
  refine ⟨part1, fun hny hw => ?_⟩
  have hlog : Real.log n < r * Real.log y := by
    have h := Real.log_lt_log hn0 hny
    rwa [Real.log_pow] at h
  have h3 : Real.log n / Real.log y < r := by
    rw [div_lt_iff₀ hly]
    linarith
  have hcard : (n.primeFactors.card : ℝ) < r + 1 := by linarith
  have hcard' : n.primeFactors.card < r + 1 := by exact_mod_cast hcard
  exact Nat.lt_succ_iff.mp hcard'
