import Mathlib
import Conjectures.Goldbach.Anon01Shift.Conclusion

theorem Conjectures.Goldbach.Anon01Shift : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ h : ℕ, 1 ≤ h → h ≤ X → |∑ n ∈ Finset.Icc 1 X, a n * l (n+h)| ≤ C * X * Real.log X ^ (8/(3*Real.pi)-2+ε)) := by
  exact fun ε hε => DeltaShift.close_gap hε
