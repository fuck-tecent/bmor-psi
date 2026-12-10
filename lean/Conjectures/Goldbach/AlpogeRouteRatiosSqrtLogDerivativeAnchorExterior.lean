import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Tail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Normalize
open MeasureTheory
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s/χ.LFunction s
    let pairs := fun (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*D q χ (s+α)*D q (star χ) (t+β)
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let term := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      let α := 5/2-η
      ∫ p : ℝ × ℝ in {p | H q < |p.1| ∨ H q < |p.2|},
        let s := line η p.1
        let t := line η p.2
        ‖W s t*(pairs q α 0 s t+pairs q 0 α s t-pairs q α α s t)‖
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N →
        (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
          (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
            if hq : q = 0 then 0 else @term q ⟨hq⟩ η) ≤ 3*(2 : ℝ)^(-90 : ℝ)/η^2) := by
  classical
  intro GRH sinc w W line D pairs H term hg η he he' N hN
  apply AnchorExterior.collect hN he he' (fun q => if hq : q=0 then 0 else @term q ⟨hq⟩ η)
  intro q hq
  have hn : q ≠ 0 := by omega
  letI : NeZero q := ⟨hn⟩
  rw [dite_eq_right hn]
  exact AnchorExterior.tail hg he he' (by omega : 3≤q)
