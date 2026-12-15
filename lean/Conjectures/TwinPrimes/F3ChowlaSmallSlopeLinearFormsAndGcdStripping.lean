import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.Conclusion

/- L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping
   OurGoldbachProofs/fq-char3-exp-two-point-chowla, HarvestStatements.Task06Stmt -/
theorem Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping :
(∀ (a b c d X : Polynomial (ZMod 3)),
  Polynomial.Monic a →
  let q : Polynomial (ZMod 3) := Polynomial.divByMonic b a
  let r : Polynomial (ZMod 3) := Polynomial.modByMonic b a
  let X' : Polynomial (ZMod 3) := X + q
  let d' : Polynomial (ZMod 3) := d - c * q
  a * X + b = a * X' + r ∧
  c * X + d = c * X' + d' ∧
  Polynomial.degree r < Polynomial.degree a ∧
  a * d' - c * r = a * d - c * b) ∧
(∀ (A F₀ : ℕ),
  1 ≤ A → 1 ≤ F₀ →
  (ArithmeticFunction.moebius (A * F₀) : ℤ) =
    ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ *
      (Nat.divisors (Nat.gcd A F₀)).sum (fun E => ArithmeticFunction.moebius E)) ∧
(∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial (ZMod 3))),
      (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : Polynomial (ZMod 3)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ)))) := by
  exact Chowla06.task06
