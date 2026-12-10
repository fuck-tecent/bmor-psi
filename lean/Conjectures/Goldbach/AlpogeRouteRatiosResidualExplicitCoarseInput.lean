import Conjectures.Goldbach.AlpogeRouteRatiosResidualExplicitCoarseInput.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse
import Conjectures.Goldbach.AlpogeRouteRatiosTrueAverageExplicitCoarse
theorem Conjectures.Goldbach.AlpogeRouteRatiosResidualExplicitCoarseInput : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let g : ℂ → ℂ := fun z => if z=1 then 1 else (z-1)*riemannZeta z
    let Zreg := fun (q : ℕ) (z : ℂ) =>
      g z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))
    let U := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*Zreg q (a+b)*Bq q a b s t -
        Hq q a b*Zreg q (2-a-b)*Bq q (1-b) (1-a) s t
    let model := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      let v := a+b-1
      if v=0 then deriv (fun z : ℂ => U q (a+z/2) (b+z/2) s t) 0 else U q a b s t/v
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)
    RiemannHypothesis → ∀ (η r T : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 → 0 ≤ T →
      let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
      let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
      let D := (1+1/(r-1/2))*Real.exp (h+4*j)
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖R q a b s t-model q a b s t‖ ≤
        (36*D^2+C η)*(q : ℝ)^(max 6 (9/4+j))*(4+4*T)^(max 32 (j+2))) := by
  exact ResidualCoarse.assemble Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse Conjectures.Goldbach.AlpogeRouteRatiosTrueAverageExplicitCoarse
