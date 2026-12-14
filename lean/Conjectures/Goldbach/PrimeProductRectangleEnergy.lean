import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleFullLocal

theorem Conjectures.Goldbach.PrimeProductRectangleEnergy : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (K M : ℕ) (A B : Finset ℕ),
      32 ≤ K → M^25 ≤ K^3 → K^3 < (M+1)^25 →
      A.card = M → B.card = M →
      (∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      (∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) →
      let T := (A.product B).image (fun u => 2*(u.1*u.2))
      let U := T.product T
      (((U.product U).filter (fun u =>
        u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ)^2 ≤ C*(K : ℝ)^ε*(M : ℝ)^11) := by
  exact RectangleFullLocal.proof_local
