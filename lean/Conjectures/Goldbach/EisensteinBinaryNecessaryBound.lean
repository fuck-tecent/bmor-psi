import Mathlib

theorem Conjectures.Goldbach.EisensteinBinaryNecessaryBound : (by
    classical
    exact ∀ p q : QuadraticAlgebra ℤ (-1) 1, Prime p → Prime q →
      0 < p.re → 0 < p.im → 0 < q.re → 0 < q.im →
      2 ≤ (p + q).re ∧ 2 ≤ (p + q).im) := by
  intro p q _ _ hpr hpi hqr hqi
  constructor <;> simp <;> omega
