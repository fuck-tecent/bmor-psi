import Mathlib
theorem Conjectures.Goldbach.Hx1454RowDeterminant : (by
  classical
  exact
    ∀ x y q U V J U' V' J' : ℤ, (IsCoprime x q) → (U * x - V * y = q * J) → (U' * x - V' * y = q * J') → q ∣ U * V' - V * U') := by
  intro x y q U V J U' V' J' hcop h1 h2
  have key : x * (U * V' - V * U') = q * (J * V' - J' * V) := by
    linear_combination V' * h1 - V * h2
  have hdvd : q ∣ x * (U * V' - V * U') := ⟨J * V' - J' * V, key⟩
  have hdvd' : q ∣ (U * V' - V * U') * x := by
    rw [mul_comm]
    exact hdvd
  exact hcop.symm.dvd_of_dvd_mul_right hdvd'
