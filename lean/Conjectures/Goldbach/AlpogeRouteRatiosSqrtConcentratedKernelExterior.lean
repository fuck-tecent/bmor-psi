import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Assembly

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let W := fun s t : ℂ =>
      Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1) *
        mellin (fun u => (w u : ℂ)) (s+t+1)
    let H := fun q : ℕ => 80*Real.log (2*(q : ℝ))+440
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let A := fun (q : ℕ) (η x : ℝ) => Real.log (2*(q : ℝ))/η*(16+|x|)
    let f := fun (q : ℕ) (η : ℝ) (p : ℝ × ℝ) =>
      (q : ℝ)*A q η p.1*A q η p.2*‖W (point η p.1) (point η p.2)‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      (∀ q : ℕ, 3 ≤ q → MeasureTheory.Integrable (f q η)) ∧
      ∀ N : ℕ, 4000000000000000000 ≤ N →
        (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
            ∫ p : ℝ × ℝ in {p | H q < |p.1| ∨ H q < |p.2|}, f q η p) ≤
          (2 : ℝ)^(-90 : ℝ)/η^2) := by
  dsimp only
  intro η he he'
  exact ⟨fun q hq => (ConcentratedExterior.bound hq he he').1,
    fun N hN => ConcentratedExterior.finish he he' N hN⟩
