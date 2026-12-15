import Mathlib
import Conjectures.Goldbach.Shimura1975DeltaFourierHeckeRecurrence.Bridge
import Conjectures.Goldbach.Anon06Mobius.Prime

theorem Conjectures.Goldbach.Shimura1975DeltaFourierHeckeRecurrence : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    (∀ z : ℂ, ∀ h : 0 < z.im,
      HasSum (fun n : ℕ => (tau (n+1) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z))
        (ModularForm.discriminant ⟨z,h⟩)) ∧
    (∀ p : ℕ, Nat.Prime p →
      (∀ r : ℕ, tau (p^(r+2)) = tau p * tau (p^(r+1)) - (p : ℤ)^11 * tau (p^r)) ∧
      (∀ r : ℕ, tau (p^r)^2 ≤ ((r : ℤ)+1)^2 * (p : ℤ)^(11*r)) ∧
      ∀ u : ℂ, ‖u‖ < 1 →
        HasSum (fun r : ℕ => (tau (p^r) : ℂ)^2 / (p : ℂ)^(11*r) * u^r)
          ((1+u) / ((1-u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2)*u + u^2))))) := by
  exact DeltaSquare1975.assemble DTauPack.allPrimes
