import Main
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.GuthMaynard2024LargeValuesAndPrimes17over30.Transfer

theorem Conjectures.Goldbach.GuthMaynard2024LargeValuesAndPrimes17over30 : (letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ C_gm : ℝ, 0 < C_gm ∧
    ∀ (N R : ℕ) (T V : ℝ) (b : ℕ → ℂ) (t : Fin R → ℝ),
      1 ≤ N → 2 ≤ T → 0 < V →
      (∀ n ∈ Finset.Icc N (2 * N), ‖b n‖ ≤ 1) →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → 1 ≤ |t r₁ - t r₂|) →
      (∀ r : Fin R,
        V ≤ ‖∑ n ∈ Finset.Icc N (2 * N),
          b n * Complex.exp (Complex.I * (((t r * Real.log (n : ℝ)) : ℝ) : ℂ))‖) →
      (R : ℝ) ≤
        C_gm * ((T + (N : ℝ)) ^ ε) *
          (((N : ℝ) ^ 2) * (V ^ (-(2 : ℝ))) +
           ((N : ℝ) ^ ((18 : ℝ) / 5)) * (V ^ (-(4 : ℝ))) +
           T * ((N : ℝ) ^ ((12 : ℝ) / 5)) * (V ^ (-(4 : ℝ))))) ∧
(∀ (ε A : ℝ), 0 < ε → 0 < A →
  ∃ C_si : ℝ, 0 < C_si ∧
    ∀ (x y : ℝ),
      3 ≤ x → (x ^ (((17 : ℝ) / 30) + ε)) ≤ y → y ≤ x →
      |(∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n) - y| ≤
        C_si * y / ((Real.log x) ^ A))) := by
  constructor
  · exact LargeValuesTransfer.transfer Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.2.1
      GMEndpoint.endpoint_bound GMEndpoint.one_bound
  · exact GMShortInterval.from_psi (fun t ht => (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le)
