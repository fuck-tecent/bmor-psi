import Mathlib
import Conjectures.TwinPrimes.F3ChowlaPelletDiscriminantAndCubicShiftCharacter.Closure

theorem Conjectures.TwinPrimes.F3ChowlaPelletDiscriminantAndCubicShiftCharacter : (((∀ (a b c : Polynomial (ZMod 3)),
    let F : Polynomial (ZMod 3) := a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3
    Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 ∧
    F - Polynomial.X * Polynomial.hasseDeriv 1 F = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 ∧
    Polynomial.X * Polynomial.hasseDeriv 1 F - Polynomial.hasseDeriv 1 Polynomial.X * F =
      -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3)) ∧
 (let A : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
  let g₀ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X ^ 2
  let g₁ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X + Polynomial.X ^ 2
  Polynomial.X * Polynomial.hasseDeriv 1 g₀ - Polynomial.hasseDeriv 1 Polynomial.X * g₀ =
    Polynomial.X * Polynomial.hasseDeriv 1 g₁ - Polynomial.hasseDeriv 1 Polynomial.X * g₁ ∧
  Polynomial.X ∣ Polynomial.hasseDeriv 1 g₀ ∧
  ¬ (Polynomial.X ∣ Polynomial.hasseDeriv 1 g₁))) ∧
(∀ (K : Type) [Field K] [Fintype K],
  ringChar K = 3 →
  Function.Bijective (fun x : K => x ^ 3) ∧
  ∀ (A B : K), B ≠ 0 → ∃! t : K, ∀ w : K, A + B * w ^ 3 = B * (w + t) ^ 3) ∧
(∀ (η : ℝ), 0 < η → η < 1 →
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (n d e : ℕ), 1 ≤ n → d + e ≤ n →
      19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * (n : ℝ) →
      ∀ (MA : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MA ↔ Polynomial.Monic X ∧ X.natDegree = n - d - e) →
      ∀ (mu : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
      ∀ (D M a_star a_D h : Polynomial (ZMod 3)) (lam : ZMod 3),
        (lam = 1 ∨ lam = -1) →
        h ≠ 0 →
        Polynomial.Monic D → D.natDegree = d →
        Polynomial.Monic M → M.natDegree = e →
        IsCoprime D M → IsCoprime (D * M) h →
        M * a_D = Polynomial.C lam * D * a_star + h →
        (∀ X ∈ MA, Polynomial.Monic (M * X + a_star) ∧ (M * X + a_star).natDegree = n - d ∧
          Polynomial.Monic (Polynomial.C lam * D * X + a_D) ∧
          (Polynomial.C lam * D * X + a_D).natDegree = n - e) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        ‖((3 : ℂ) ^ (n - d - e))⁻¹ *
          MA.sum (fun X =>
            ψ (X - Polynomial.X ^ (n - d - e)) *
              (mu (M * X + a_star) : ℂ) *
              (mu (Polynomial.C lam * D * X + a_D) : ℂ))‖ ≤
          C * (3 : ℝ) ^ (-(c * (n : ℝ))))) := by
  exact Chowla02.task02
