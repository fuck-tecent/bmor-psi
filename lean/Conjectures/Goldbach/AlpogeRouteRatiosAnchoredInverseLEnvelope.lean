import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope.Assembly
import Conjectures.Goldbach.AlpogeRoutePostGrhAnchoredLogDerivative
/- Uses the public AlpogeRoutePostGrhAnchoredLogDerivative at e0987a60. -/
theorem Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope : (by
  classical
  exact
    ∀ (η r : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    0 ≤ j ∧ 0 < D ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, s.re = 1/2+η →
          max ‖χ.LFunction s‖ ‖(χ.LFunction s)⁻¹‖ ≤
            D*((q : ℝ)*(2+|s.im|))^(j/2)) := by
  exact AnchoredInverse.assemble Conjectures.Goldbach.AlpogeRoutePostGrhAnchoredLogDerivative
