import Conjectures.Goldbach.AlpogeRouteRatiosTrueAverageExplicitCoarse.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope
theorem Conjectures.Goldbach.AlpogeRouteRatiosTrueAverageExplicitCoarse : (by
  classical
  exact
    ∀ (η r T : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 → 0 ≤ T →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)‖ ≤
        36*D^2*(q : ℝ)^(3-a.re-b.re+j)*(2+T)^j*(1+T)^2) := by
  exact CoarseTrueAverage.assemble Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelope Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope
