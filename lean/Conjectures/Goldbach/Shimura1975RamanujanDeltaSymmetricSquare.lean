import Mathlib
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Shimura1975PositiveLogDerivative
import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing
import Conjectures.Goldbach.Shimura1975LocalZeroContribution
import Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay

private theorem assembleShimuraDelta : ((by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3))) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I))) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β))) →
(by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β)) →
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∀ L H : ℂ → ℂ, Differentiable ℂ L → Differentiable ℂ H →
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) →
      (∀ s : ℂ, H (1-s) = H s) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) →
      (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹))) := by
  intro quotient positive boundary localEstimate strip decay
  obtain ⟨L, H, hL, hH, hEuler, hsym, hgrowth⟩ := quotient
  have hprod := fun s hs => (hEuler s hs).1
  obtain ⟨B, hB, hbound⟩ := hgrowth
  have hLbound := fun s => le_trans (le_add_of_nonneg_left (norm_nonneg (H s))) (hbound s)
  obtain ⟨hpoly, hdecay⟩ := decay L H hL hH hEuler hsym
    ⟨B, hB, hLbound⟩
  have hpos := (positive L hprod).2
  have hboundary := boundary L hL hprod hpos
  have hlocal := localEstimate L hL hprod hpoly
  obtain ⟨c,hc, hstrip⟩ := strip L hL hboundary hpos hlocal
  exact ⟨L,H,hL,hH,hEuler,hsym,⟨c,hc,hstrip⟩,hdecay⟩

theorem Conjectures.Goldbach.Shimura1975RamanujanDeltaSymmetricSquare : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) :=
  assembleShimuraDelta
    Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
    Conjectures.Goldbach.Shimura1975PositiveLogDerivative
    Conjectures.Goldbach.Shimura1975BoundaryNonvanishing
    Conjectures.Goldbach.Shimura1975LocalZeroContribution
    Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip
    Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
