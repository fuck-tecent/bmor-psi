import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Main

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin : (by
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
    let weight := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        (w (((p.1 : ℝ)+(p.2 : ℝ))/N)).re *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s/χ.LFunction s
    let pairs := fun (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*D q χ (s+α)*D q (star χ) (t+β)
    let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*χ (p.1 : ZMod q)*(star χ) (p.2 : ZMod q)
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ α β : ℝ, 0 ≤ α → α ≤ 5/2 → 0 ≤ β → β ≤ 5/2 →
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q α β s t
      let g := fun p : ℕ × ℕ => 
        let aWeight : ℝ := if p.1 = 0 ∨ p.2 = 0 then 0
          else weight N p*(p.1 : ℝ)^(-α)*(p.2 : ℝ)^(-β)
        (aWeight : ℂ)*coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p)/((2*Real.pi)^2 : ℝ) = ∑' p : ℕ × ℕ, g p) := by
  exact ShiftedLogMellin.main_proof
