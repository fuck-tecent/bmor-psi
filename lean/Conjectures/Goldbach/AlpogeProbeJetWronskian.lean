import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetWronskian : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ P Q : Polynomial ℚ,
      Polynomial.derivative (P.comp U) * Q.comp U - P.comp U * Polynomial.derivative (Q.comp U) =
      (r-X) * ((Polynomial.derivative P * Q - P * Polynomial.derivative Q).comp U)) := by
  intro N X r U P Q
  simp only [U, r, X, Polynomial.derivative_comp, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_C]
  ring
