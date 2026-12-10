import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0
    let C := fun q : ℕ => ∏' p : ℕ,
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun (q h : ℕ) =>
      let b : ℕ := if Even q then 1 else 2
      if b ∣ h then (b : ℝ)*C q*(∑ d ∈ (h/b).divisors.filter (fun d => d.Coprime q), a d)
      else 0
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ)/(q.totient : ℂ))^2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1-2/(p : ℂ)+(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2 else 1) *
        (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(z-1)))
    let count : ℕ → ℕ := fun q =>
      if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        if q=1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
    ∀ N : ℕ, 4000000000000000000 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let z := fun y : ℝ => (δ : ℂ)+(y : ℂ)*Complex.I
      let f := fun y : ℝ =>
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
          (count q : ℂ)*((N : ℂ)/q)^(z y)*K q (z y)) *
          ((Real.pi/8 : ℝ) : ℂ)*mellin w (z y+2)
      MeasureTheory.Integrable f ∧
      ‖(∫ y : ℝ, f y)/(((N.totient : ℝ)*(2*Real.pi) : ℝ) : ℂ)‖ ≤ 1/256) := by
  exact SmallConductorMain.assemble Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
