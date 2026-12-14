import Mathlib

theorem Conjectures.PlanarJacobian.FiberUnramifiedTangent : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (P Q : A) (a v : Fin 2 → k), IsUnit (J P Q) → v ≠ 0 →
    let D : A → k := fun H =>
      MvPolynomial.eval a (MvPolynomial.pderiv 0 H) * v 0 +
      MvPolynomial.eval a (MvPolynomial.pderiv 1 H) * v 1
    D P = 0 → D Q ≠ 0) := by
  classical
  intro k _ _ A J P Q a v hu hv D hP hQ
  let p₀ := MvPolynomial.eval a (MvPolynomial.pderiv 0 P)
  let p₁ := MvPolynomial.eval a (MvPolynomial.pderiv 1 P)
  let q₀ := MvPolynomial.eval a (MvPolynomial.pderiv 0 Q)
  let q₁ := MvPolynomial.eval a (MvPolynomial.pderiv 1 Q)
  have hdet : p₀ * q₁ - p₁ * q₀ ≠ 0 := by
    simpa only [J, map_sub, map_mul, p₀, p₁, q₀, q₁] using
      (hu.map (MvPolynomial.eval a)).ne_zero
  change p₀ * v 0 + p₁ * v 1 = 0 at hP
  change q₀ * v 0 + q₁ * v 1 = 0 at hQ
  have h₀ : (p₀ * q₁ - p₁ * q₀) * v 0 = 0 := by
    linear_combination q₁ * hP - p₁ * hQ
  have h₁ : (p₀ * q₁ - p₁ * q₀) * v 1 = 0 := by
    linear_combination p₀ * hQ - q₀ * hP
  apply hv
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_left hdet
  · exact (mul_eq_zero.mp h₁).resolve_left hdet
