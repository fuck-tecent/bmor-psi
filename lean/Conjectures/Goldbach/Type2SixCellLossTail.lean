import Conjectures.Goldbach.Type2SixCellLossTail.BandTransfer
import Conjectures.Goldbach.Type2SixCellLossTail.DeviationCount

theorem Conjectures.Goldbach.Type2SixCellLossTail : (
by
  classical
  exact
    let e := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ)^(1/16 : ℝ)⌋₊
    let B := fun n : ℕ => ⌊(n : ℝ)^(2/3 : ℝ)⌋₊
    let Q₁ := fun n : ℕ => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * Q₁ n * (Nat.log 2 (n+2))^2
    let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
    let c := fun n a : ℕ => ∑ d ∈ a.divisors.filter (fun d => U n < d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let w := fun n m : ℕ => ∑ a ∈ m.divisors.filter
      (fun a => U n < a ∧ a ≤ B n ∧ U n < m/a),
      c n a * ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n : ℕ) (t : ℝ) => ∑ m ∈ Finset.range (n+1),
      (w n m : ℂ) * e ((m : ℝ)*t)
    let K := fun n : ℕ => (intervalIntegral ((wide n)ᶜ.indicator
      (fun t => (S n t)^2 * e (-(n : ℝ)*t))) (0 : ℝ) 1 MeasureTheory.volume).re
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ioc X (2*X)).filter (fun n => Even n ∧ K n < -(n : ℝ)/288)).card : ℝ)
        ≤ C * (X : ℝ)^(1/2-δ)
) := by
  classical
  have h := SixCellResearch.count_of_signed_comparison SixCellTransfer.K
    (SixCellTransfer.signed_comparison LFunction_eq_zero_re)
  exact h
