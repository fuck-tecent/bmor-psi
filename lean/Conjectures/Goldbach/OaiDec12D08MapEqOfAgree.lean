import Mathlib

theorem Conjectures.Goldbach.OaiDec12D08MapEqOfAgree : (by
  classical
  exact
    let qbar := algebraicClosure ℚ ℂ
    ∀ {σ τ : qbar →+* ℂ} (p : Polynomial qbar)
        (h : Set.EqOn σ τ p.coeffs), p.map σ = p.map τ) := by
  classical
  intro qbar σ τ p h
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  by_cases hi : p.coeff i = 0
  · simp [hi]
  · exact h (Polynomial.coeff_mem_coeffs hi)
