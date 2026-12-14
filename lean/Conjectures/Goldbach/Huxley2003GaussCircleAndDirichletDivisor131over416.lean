import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.LadderFinal

/-- The simultaneous pointwise lattice and divisor estimate at exponent
131/416 + ε for all positive real ε. The proof supplies Euler's constant
and a uniform pre-absorption bound with loss (1 + log N)^16. -/
theorem Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416 :
  letI := Classical.propDecidable;
  ∃ γ : ℝ,
    Filter.Tendsto
      (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
      Filter.atTop (nhds γ) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 2 ≤ N →
          |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
            Real.pi * (N : ℝ)| ≤
            C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
          |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
            ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
            C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)
:= Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp.Rider.Extreme.frozen
