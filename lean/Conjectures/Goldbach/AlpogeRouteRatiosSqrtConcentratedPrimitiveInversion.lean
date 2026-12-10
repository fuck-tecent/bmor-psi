import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion.Inversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion.Decay
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1100000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion : (by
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
    let weight := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        (w (((p.1 : ℝ)+(p.2 : ℝ))/N)).re *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*(deriv χ.LFunction s/χ.LFunction s)*
          (deriv (star χ).LFunction t/(star χ).LFunction t)
    let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*χ (p.1 : ZMod q)*(star χ) (p.2 : ZMod q)
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q s t
      let g := fun p : ℕ × ℕ => (weight N p : ℂ)*coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p)/((2*Real.pi)^2 : ℝ) = ∑' p : ℕ × ℕ, g p) := by
  letI : ConcentratedKernel.Decay := ConcentratedKernel.decay_proof
  exact ConcentratedInversion.main_proof
