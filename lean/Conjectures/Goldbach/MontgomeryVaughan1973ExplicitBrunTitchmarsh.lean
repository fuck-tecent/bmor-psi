import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.BrunTitchmarshFull

/- The interval large sieve estimate is due to Montgomery and Vaughan.
The finite wheel and weighted large sieve formalization is adapted from
the analytic number theory library of lixiang90 under Apache License 2.0,
as vendored in the project at 0851ae8f. We specialize to the interval from zero
and compare the two finite prime-count conventions. -/

theorem Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh : (letI := Classical.propDecidable;
∀ (x : ℝ) (q a : ℕ),
  1 ≤ q → (q : ℝ) < x → Nat.Coprime a q →
  ((((Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ p % q = a % q)).card : ℝ)) ≤
    2 * x / (((Nat.totient q : ℝ)) * Real.log (x / (q : ℝ)))) := by
  classical
  intro x q a hq hx _
  have h := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two (x:=0) (y:=x) (q:=q) (a:=a)
    le_rfl hq hx
  simp only [zero_add,AnalyticNumberTheory.PrimeDistribution.piAP,
    AnalyticNumberTheory.PrimeDistribution.primeCountingAP] at h
  simp at h
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
