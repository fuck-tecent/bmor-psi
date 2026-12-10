import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonalBudget.Mass
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonalBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

/- The totient product estimate is SqrtPrincipalEndpoint.totient_bound, community proof eced0e76. -/
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonalBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    let f := fun (N n : ℕ) => ((n : ℝ)/N)*w (2*(n : ℝ)/N)*(ArithmeticFunction.vonMangoldt n)^2
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (f N) ∧ (∑' n : ℕ, f N n)/((N : ℝ)*(N.totient : ℝ)) ≤ 1/2^18) := by
  intro sinc w f N hN
  have hN0 : 0 < N := by omega
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN0
  have hlarge : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hs,hm⟩ := DirectDiagonalBound.mass N (by omega)
  have hb := DirectDiagonalBound.scalar hlarge (SqrtPrincipalEndpoint.totient_bound hN0)
  rw [← mul_div_assoc,div_le_iff₀ hφ] at hb
  exact ⟨hs,(div_le_iff₀ (mul_pos hNr hφ)).2 (hm.trans (hb.trans_eq (by ring)))⟩
