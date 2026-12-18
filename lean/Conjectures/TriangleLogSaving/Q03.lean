import Conjectures.TriangleLogSaving.Q03.Solution

/- Independent proof, assuming exactly the stated Selberg input and RH.
The continuous small windows are transferred by averaging over
disjoint octaves. For the large windows, mean squares of zero
polynomials follow from Mellin smoothing and the local zero count.
Split at height M/h; sum the resulting log-squared estimate over
the remaining scales. The endpoint terms use the discrete Cramer
estimate, and the last step is a finite convolution identity. -/
theorem Conjectures.TriangleLogSaving.Q03 : (
(
  RiemannHypothesis →
  let ψ := fun x : ℝ => ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 10 ≤ X →
  let H := X * Real.exp (-(Real.log X)^(2/3:ℝ))
  let J := fun h : ℝ => (∫ x in Set.Icc X (2*X), (ψ (x+h)-ψ x-h)^2)/h^2
  MeasureTheory.IntegrableOn J (Set.Icc 1 H) ∧ (∫ h in Set.Icc 1 H, J h) ≤ C*X*(Real.log X)^2
) →
(
  RiemannHypothesis →
  (
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
    let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
    let L := fun n h : ℕ => A n h - A n (2*h)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
     (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n), |L n (2^i)|) ≤ C*n*(Real.log n)^2
  ) ∧
  (
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)
) := by
  exact StepVariance.complete
