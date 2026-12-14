import Mathlib
import Main
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation
import Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
import Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps.Distribution
import Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps.Gaps

theorem Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps : (letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (A : ℝ), 0 < A →
      ∃ C_st : ℝ, 0 < C_st ∧
        ∀ (x : ℝ) (a : ℤ),
          3 ≤ x →
          ∑ q ∈ (Finset.Icc 1 ⌊x ^ (((21 : ℝ) / 40) - ε)⌋₊).filter
            (fun q : ℕ =>
              Nat.Coprime q (Int.natAbs a) ∧
              (∀ p : ℕ, p.Prime → ¬(p ^ 2 ∣ q)) ∧
              (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < (x ^ δ))),
            |(((Finset.Icc 1 ⌊x⌋₊).filter
                (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) -
             (((Finset.Icc 1 ⌊x⌋₊).filter
                (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card : ℝ) /
               (Nat.totient q : ℝ)| ≤
          C_st * x / ((Real.log x) ^ A)) ∧
(∀ (ε : ℝ), 0 < ε →
  ∃ C_gap : ℝ, 0 < C_gap ∧
    ∀ (x : ℝ), 2 ≤ x →
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime),
        ∑ p_next ∈ (Finset.Icc (p + 1) (2 * ⌊x⌋₊)).filter
          (fun q : ℕ => q.Prime ∧ ∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime),
          (((p_next - p : ℕ) : ℝ) ^ 2) ≤
      C_gap *
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) *
        (x ^ (((23 : ℝ) / 100) + ε)))) := by
  have h3 := Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
  have h2 := Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation
  have hGRH := LFunction_eq_zero_re
  constructor
  · intro ε he
    obtain ⟨δ, hd, bound⟩ := StadlmannSmooth.distribution h3 h2 ε he
    refine ⟨δ, hd, fun A hA => ?_⟩
    obtain ⟨C, hC, h⟩ := bound A hA
    refine ⟨C, hC, fun x a hx => ?_⟩
    refine le_trans (le_of_eq ?_) (h x a hx)
    refine Finset.sum_congr (by ext; simp only [StadlmannSmooth.family, Finset.mem_filter]) ?_
    intro q _
    congr 5 <;> first | apply Subsingleton.elim | ext; simp only [Finset.mem_filter]
  · intro ε he
    obtain ⟨C, hC, h⟩ := StadlmannGaps.gaps hGRH ε he
    refine ⟨C, hC, fun x hx => ?_⟩
    convert h x hx using 1
    · refine Finset.sum_congr (by ext; simp only [Finset.mem_filter]) ?_
      intro p _
      exact Finset.sum_congr (by ext; simp only [StadlmannGaps.nextPrimes, Finset.mem_filter])
        (fun _ _ => rfl)
    · congr 4 <;> first | apply Subsingleton.elim | ext; simp only [Finset.mem_filter]
