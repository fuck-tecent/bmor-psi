import Mathlib
import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.SatheSelberg

theorem Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic : (letI := Classical.propDecidable;
    ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto
        (fun N : ℕ =>
          ((((Finset.Icc 1 N).filter (fun n : ℕ => (Nat.primeFactors n).card = k)).card : ℝ) /
            (((N : ℝ) / Real.log (N : ℝ)) *
              ((Real.log (Real.log (N : ℝ))) ^ (k - 1) / ((Nat.factorial (k - 1)) : ℝ)))))
        Filter.atTop
        (nhds 1)) := by
  classical
  intro k hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcast : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ))))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast))
  have hu := ArithmeticFunction.uniform_satheSelberg_cardDistinctFactors
    (C := 1) zero_lt_one (ε / 2) (half_pos hε)
  filter_upwards [hcast.eventually hu, hlog.eventually_ge_atTop (k : ℝ)] with N hN hkN
  have h := hN k hk (by simpa using hkN)
  have count_eq (d : DecidablePred (fun n : ℕ ↦ n.primeFactors.card = k)) :
      (@Finset.filter ℕ (fun n : ℕ ↦ n.primeFactors.card = k) d (Finset.Icc 1 N)).card =
        ArithmeticFunction.cardDistinctFactorsCount k (N : ℝ) := by
    rw [ArithmeticFunction.cardDistinctFactorsCount_def, Nat.floor_natCast]
    apply congrArg Finset.card
    ext n
    constructor
    · intro hn
      obtain ⟨hnI, hnΩ⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnI,
        (ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors (n := n)).trans hnΩ⟩
    · intro hn
      obtain ⟨hnI, hnΩ⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnI,
        (ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors (n := n)).symm.trans hnΩ⟩
  rw [Real.dist_eq, count_eq]
  simpa only [mul_div_assoc] using h.trans_lt (half_lt_self hε)
