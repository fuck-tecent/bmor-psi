import Mathlib
import Main
import Conjectures.Goldbach.AlpogeRoutePostGrhRieszLogDerivative.Proof

theorem Conjectures.Goldbach.AlpogeRoutePostGrhRieszLogDerivative : (by
  classical
  exact
    let C := fun δ : ℝ => (1440+(1440*Real.log 48+1/δ)/Real.log (47/46))*11+8
    let E := fun (q : ℕ) (η δ X y : ℝ) =>
      4*C δ/(η-δ)*X^(-(η-δ))*(Real.log ((q : ℝ)*(2+|y|))+2)
    let a := fun (s : ℂ) (X : ℝ) (n : ℕ) =>
      (ArithmeticFunction.vonMangoldt n : ℂ)*(n : ℂ)^(-s)*((1-(n : ℝ)/X : ℝ) : ℂ)
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s / χ.LFunction s
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (η δ X : ℝ), 0 < η → η ≤ 1/16 → 0 < δ → δ ≤ η/2 → 2 ≤ X →
        ∀ s : ℂ, s.re = 1/2+η →
          ‖-D q χ s - (∑ n ∈ Finset.Icc 1 (Nat.floor X), χ (n : ZMod q)*a s X n)‖ ≤
            E q η δ X s.im) :=
  Conjectures.Goldbach.AlpogeRoutePostGrhRieszLogDerivative.proof_from_grh
    LFunction_eq_zero_re
