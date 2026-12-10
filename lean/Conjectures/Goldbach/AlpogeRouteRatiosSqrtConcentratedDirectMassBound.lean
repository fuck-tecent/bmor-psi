import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDirectMassBound.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget
set_option maxRecDepth 7000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDirectMassBound : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => (((x^64)*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*(deriv χ.LFunction s/χ.LFunction s)*
          (deriv (star χ).LFunction t/(star χ).LFunction t)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    let term := fun (N : ℕ) (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ,
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q s t
    let L := fun (N : ℕ) (η : ℝ) =>
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else @term N η q ⟨hq⟩).re/
          ((N : ℝ)*(N.totient : ℝ)*(2*Real.pi)^2)
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
        Pmain N+L N η-(33/1024) ≤ mass N) := by
  exact ConcDirectMass.assemble Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget
