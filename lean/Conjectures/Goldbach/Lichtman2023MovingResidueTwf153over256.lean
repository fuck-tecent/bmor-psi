import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFinal

/-! Distribution at exponent 153/256 for a moving signed residue and triply
well-factorable weights. The GRH input comes from the verified theorem in Main. -/

theorem Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256 : (letI := Classical.propDecidable;
∀ (ε A : ℝ), 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
  ∃ C_mr : ℝ, 0 < C_mr ∧
    ∀ (x Q : ℝ) (a : ℤ) (lam : ℕ → ℝ),
      3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((153 : ℝ) / 256) - ε)) →
      a ≠ 0 → (Int.natAbs a : ℝ) ≤ (x ^ (1 + ε / 4)) →
      (∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam q = 0) →
      (∀ (R S T : ℝ), 1 ≤ R → 1 ≤ S → 1 ≤ T → R * S * T = Q →
        ∃ (α β γ : ℕ → ℝ),
          (∀ n : ℕ, |α n| ≤ 1 ∧ ((n = 0 ∨ R < (n : ℝ)) → α n = 0)) ∧
          (∀ n : ℕ, |β n| ≤ 1 ∧ ((n = 0 ∨ S < (n : ℝ)) → β n = 0)) ∧
          (∀ n : ℕ, |γ n| ≤ 1 ∧ ((n = 0 ∨ T < (n : ℝ)) → γ n = 0)) ∧
          (∀ q : ℕ, 1 ≤ q →
            lam q = ∑ r ∈ q.divisors, ∑ s ∈ (q / r).divisors,
              α r * β s * γ (q / (r * s)))) →
      |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        lam q *
          ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
        C_mr * x / ((Real.log x) ^ A)) := by
  exact MR.moving
