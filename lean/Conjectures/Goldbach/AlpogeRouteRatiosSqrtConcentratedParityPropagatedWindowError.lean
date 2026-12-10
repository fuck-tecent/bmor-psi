import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Tail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity

/- Use the Fourier decay estimate and the Poisson kernel identity for the annulus of added zeros.
   The Euler and Gamma bounds are those of AlpogeRouteRatiosSqrtAnchoredZeroWindow. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let C := fun (N j : ℕ) (η : ℝ) =>
      let p : ℝ := 1+η+(j : ℝ)
      let A : ℝ := p+5/2
      (5/2-η)*(1/(N : ℝ))^p*Real.exp (-84/(N : ℝ)) +
        2*Real.Gamma p/(84 : ℝ)^p*
          (A^2+(2*A+1)*91*p/84+91^2*p*(p+1)/84^2)
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (η R S : ℝ), 0 < η → η ≤ 1/16 → 2 ≤ R → R ≤ S →
        let δ := fun j : ℕ => C N j η*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2)
        let A := fun (χ : DirichletCharacter ℂ q) (j : ℕ) =>
          ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖J q N χ j R η θ‖
        let energyAt := fun U : ℝ =>
          ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm q N U η θ
        |energyAt S-energyAt R| ≤
          4*∑ χ ∈ prim q, ∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℝ)*
              (2*δ (64-j)*A χ j+δ j*δ (64-j))) := by
  exact WindowPropagation.propagate (WindowPropagation.derive_tail
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    WindowEuler.re_le AnchoredWindowGamma.gamma_bound WindowFinite.finite)
