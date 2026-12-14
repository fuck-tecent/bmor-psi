import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Primeval
import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Geometry
import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.GeomCRT

/-!
Choose a lattice point on the perpendicular bisector whose norm is a
unit at the finitely many bad primes. Three orthogonal integral shifts
inside the bisector give a ternary quadratic polynomial. Its prime
values produce two lattice points of equal prime norm.
-/

theorem Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture : (by
  classical
  exact
    let isMaxPrime13 : ℤ → ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ y₃ =>
      Even (y₀ - y₂) ∧ Even (y₁ - y₃) ∧
      (4 : ℤ) ∣ (y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) ∧
      ((y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) / 4).natAbs.Prime
    ∀ z₀ z₁ z₂ z₃ : ℤ,
      Even (z₀ - z₂) → Even (z₁ - z₃) →
      ∃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℤ,
        isMaxPrime13 p₀ p₁ p₂ p₃ ∧ isMaxPrime13 q₀ q₁ q₂ q₃ ∧
        p₀ + q₀ = z₀ ∧ p₁ + q₁ = z₁ ∧ p₂ + q₂ = z₂ ∧ p₃ + q₃ = z₃) :=
  MaxGeom.conclude MaxGeom.initial MaxCore.primeval
