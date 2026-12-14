import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDSums
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDLimit

/-!
Uniform shifted and reflected Titchmarsh divisor sums with a common constant.
The hyperbola cut is made at the square root. We freeze its endpoints in
short intervals of squared moduli and apply the moving-residue estimate.
The two constants come from finite Euler products and their logarithmic
moments, with independent bounds on the truncation errors.
-/

theorem Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic : (letI := Classical.propDecidable;
∃ (C_tit β_tit : ℝ),
  1 < C_tit ∧
  (∀ P : ℕ, 3 ≤ P →
    |C_tit -
      (∏ p ∈ (Finset.Icc 2 P).filter (fun p : ℕ => p.Prime),
        (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))))| ≤
      6 / (P : ℝ)) ∧
  (∀ P : ℕ, 3 ≤ P →
    |β_tit -
      (2 * ((∑ k ∈ Finset.Icc 1 P, (1 / (k : ℝ))) - Real.log (P : ℝ)) - 1 -
       2 * (∑ p ∈ (Finset.Icc 2 P).filter (fun p : ℕ => p.Prime),
         Real.log (p : ℝ) / (((p : ℝ) ^ 2) - (p : ℝ) + 1)))| ≤
      10 * Real.log (P : ℝ) / (P : ℝ)) ∧
  (∀ A : ℝ, 0 < A →
    ∃ C_td : ℝ, 0 < C_td ∧
      (∀ (X : ℝ) (a : ℕ),
        4 ≤ X → 1 ≤ a → (a : ℝ) ≤ X / 2 →
        (let c₀ : ℝ := C_tit *
           (∏ p ∈ (Finset.Icc 2 a).filter (fun p : ℕ => p.Prime ∧ (p ∣ a)),
             ((((p : ℝ) - 1) ^ 2) / (((p : ℝ) ^ 2) - (p : ℝ) + 1)));
         let η : ℝ := β_tit + 2 *
           (∑ p ∈ (Finset.Icc 2 a).filter (fun p : ℕ => p.Prime ∧ (p ∣ a)),
             ((((p : ℝ) ^ 2) * Real.log (p : ℝ)) /
               (((p : ℝ) - 1) * (((p : ℝ) ^ 2) - (p : ℝ) + 1))));
         |(∑ n ∈ Finset.Ioc a ⌊X⌋₊,
             ArithmeticFunction.vonMangoldt n * (((n - a).divisors.card : ℕ) : ℝ)) -
          c₀ * ((X - (a : ℝ)) * Real.log (X - (a : ℝ)) + η * (X - (a : ℝ)))| ≤
          C_td * X / ((Real.log X) ^ A))) ∧
      (∀ N : ℕ, 4 ≤ N →
        (let c₀ : ℝ := C_tit *
           (∏ p ∈ (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ (p ∣ N)),
             ((((p : ℝ) - 1) ^ 2) / (((p : ℝ) ^ 2) - (p : ℝ) + 1)));
         let η : ℝ := β_tit + 2 *
           (∑ p ∈ (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ (p ∣ N)),
             ((((p : ℝ) ^ 2) * Real.log (p : ℝ)) /
               (((p : ℝ) - 1) * (((p : ℝ) ^ 2) - (p : ℝ) + 1))));
         |(∑ n ∈ Finset.Icc 1 (N - 1),
             ArithmeticFunction.vonMangoldt n * (((N - n).divisors.card : ℕ) : ℝ)) -
          c₀ * ((N : ℝ) * Real.log (N : ℝ) + η * (N : ℝ))| ≤
          C_td * (N : ℝ) / ((Real.log (N : ℝ)) ^ A))))) := by
  let _ := Classical.propDecidable
  have heq (P : ℕ) :
      (Finset.Icc 2 P).filter (fun p : ℕ => p.Prime) = TDiv.primes P := by
    ext
    simp [TDiv.primes]
  have hfac (a : ℕ) :
      (Finset.Icc 2 a).filter (fun p : ℕ => p.Prime ∧ p ∣ a) = TDiv.pf a := by
    ext
    simp [TDiv.pf]
  simp only [heq, hfac]
  obtain ⟨C, β, hC, hc, hb, hp, hq⟩ := TDiv.constants
  refine ⟨C, β, hC, hp, hq, ?_⟩
  intro A hA
  exact TDiv.both C β hc hb A hA
