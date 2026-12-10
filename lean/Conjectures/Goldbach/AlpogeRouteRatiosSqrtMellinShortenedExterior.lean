import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let num := fun (q : ℕ) [NeZero q] (e : ℕ) =>
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^e)).card
    let exterior := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      let T := 30*Real.log (2*(q : ℝ))+60
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|},
        let s := point η p.1
        let t := point η p.2
        ‖W s t * S q s t‖ +
        ‖W s t * ((num q 0 : ℂ)*X q 0 s*X q 0 t -
          (num q 1 : ℂ)*X q 1 s*X q 1 t) * K q s t‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∀ N : ℕ, 4000000000000000000 ≤ N →
      let D := N.divisors.filter (fun q => 3 ≤ q)
      (N : ℝ)^(2*η) / (N.totient : ℝ) *
        (∑ q ∈ D, if hq : q = 0 then 0 else
          @exterior q ⟨hq⟩ η) ≤ (2 : ℝ)^(-90 : ℝ)/η^2) := by
  exact ShortCutAssembly.assemble
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
    Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget
