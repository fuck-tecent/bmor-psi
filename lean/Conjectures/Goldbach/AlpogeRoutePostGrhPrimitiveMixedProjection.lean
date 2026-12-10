import Mathlib
import Main
import Conjectures.Goldbach.AlpogeRoutePostGrhPrimitiveMixedProjection.Proof

theorem Conjectures.Goldbach.AlpogeRoutePostGrhPrimitiveMixedProjection : (by
  classical
  exact
    let C := fun δ : ℝ => (1440+(1440*Real.log 48+1/δ)/Real.log (47/46))*11+8
    let E := fun (q : ℕ) (η δ X y : ℝ) =>
      4*C δ/(η-δ)*X^(-(η-δ))*(Real.log ((q : ℝ)*(2+|y|))+2)
    let a := fun (s : ℂ) (X : ℝ) (n : ℕ) =>
      (ArithmeticFunction.vonMangoldt n : ℂ)*(n : ℂ)^(-s)*((1-(n : ℝ)/X : ℝ) : ℂ)
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s / χ.LFunction s
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let K := fun (q m n : ℕ) => if (m*n).Coprime q then
      ∑ d ∈ q.divisors.filter (fun d => d ∣ m+n),
        (d.totient : ℂ)*((ArithmeticFunction.moebius (q/d) : ℤ) : ℂ)
      else 0
    let M := fun (q : ℕ) (η y : ℝ) => C η*Real.log ((q : ℝ)*(2+|y|))
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (η δ X Y : ℝ),
      0 < η → η ≤ 1/16 → 0 < δ → δ ≤ η/2 → 2 ≤ X → 2 ≤ Y →
      ∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η →
        let A := ∑ χ ∈ prim q, χ (-1 : ZMod q)*D q χ s*D q (χ⁻¹) t
        let B := ∑ m ∈ Finset.Icc 1 (Nat.floor X), ∑ n ∈ Finset.Icc 1 (Nat.floor Y),
          a s X m*a t Y n*K q m n
        let Eₛ := E q η δ X s.im
        let Eₜ := E q η δ Y t.im
        ‖A-B‖ ≤ ((prim q).card : ℝ)*
          (Eₛ*M q η t.im+Eₜ*M q η s.im+Eₛ*Eₜ)) :=
  Conjectures.Goldbach.AlpogeRoutePostGrhPrimitiveMixedProjection.proof_from_grh
    LFunction_eq_zero_re
