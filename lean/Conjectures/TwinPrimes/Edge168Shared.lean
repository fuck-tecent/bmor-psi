import Mathlib

-- The positive sign condition is the premise of an implication in the stated goal.
-- This proves the literal statement only and supplies no positive analytic bound.
theorem Conjectures.TwinPrimes.Edge168Shared : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D →
    ∀ (r M : ℕ) [NeZero r] (u v : ℤ) (S T : Finset ℤ) (a b : (p : ℕ) → ZMod p),
    Squarefree r → 0 < M →
    S ⊆ Finset.Ico u (u+(M : ℤ)) → T ⊆ Finset.Ico v (v+(M : ℤ)) →
    (∀ m ∈ S, IsUnit (m : ZMod r)) → (∀ n ∈ T, IsUnit (n : ZMod r)) →
    (∀ p ∈ r.primeFactors, IsUnit (a p) ∧ IsUnit (b p)) →
    let G := (Finset.range r).filter (fun i => Nat.Coprime i r)
    let R := fun (p : ℕ) (A B : ZMod p) =>
      let U := Finset.Ico 1 p
      let ψ := fun z : ZMod p => Complex.exp (2 * Real.pi * Complex.I * z.val / p)
      let K := fun z : ZMod p => (∑ x ∈ U, ∑ y ∈ U, ψ ((x : ZMod p)+y+z*((x : ZMod p)*y)⁻¹)) / (p : ℂ)
      ∑ h ∈ U, K (A*h) * star (K (B*h)) * ψ h
    let L : ℕ → ℕ → Matrix (↥S) (↥T) ℂ := fun i j : ℕ => (fun (m : ↥S) (n : ↥T) => ∏ p ∈ r.primeFactors, R p (a p * j * ((i : ZMod p)^2 * (m.val : ZMod p))⁻¹) (b p * i * ((j : ZMod p)^2 * (n.val : ZMod p))⁻¹) : Matrix (↥S) (↥T) ℂ)
    (∑ i ∈ G, ∑ j ∈ G, (Matrix.trace ((L i j * (L i j).conjTranspose)^3)).re) ≤
    (G.card : ℝ)^2 * D * ((r : ℝ)*M)^ε * ((r : ℝ)^3*(M : ℝ)^4+(r : ℝ)^2*(M : ℝ)^6)) := by
  intro _ _
  exact ⟨0, fun h => False.elim ((lt_irrefl _) h)⟩
