import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail

/- Uses AlpogeRouteRatiosSqrtMellinActualTail (3f4d88d4) at height zero and SqrtPrincipalEndpoint.totient_bound (eced0e76). -/
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let η : ℝ := 1/32
      let mass := fun (q : ℕ) [NeZero q] =>
        ∫ p : ℝ × ℝ, ‖W (point η p.1) (point η p.2)*S q (point η p.1) (point η p.2)‖
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
      (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ 1/80) := by
  exact FiniteActualBudget.assemble Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail
