import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Symmetry
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Polar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Aggregate
open Complex Finset MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1800000 in
theorem WindowSymmetry.reduce (factorization : (by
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
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η) : ℝ) : ℂ) *
          Complex.exp ((-20+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ χ ψ : DirichletCharacter ℂ q, χ.IsPrimitive → ψ.IsPrimitive →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        let F := fun p : ℝ × ℝ =>
          W (point η p.1) (point η p.2) *
            Complex.exp ((((Real.log (N : ℝ)*(p.1+p.2) : ℝ) : ℂ))*Complex.I) *
            T q χ R η p.1*T q ψ R η p.2
        let A := fun θ : ℝ =>
          ((1-|θ| : ℝ) : ℂ) * Complex.exp (-(2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)) *
            J q N χ R η θ*J q N ψ R η θ
        MeasureTheory.Integrable F ∧
        MeasureTheory.IntegrableOn A (Set.Icc (-1 : ℝ) 1) ∧
        (∫ p : ℝ × ℝ, F p)/(((2*Real.pi)^2 : ℝ) : ℂ) =
          (Real.exp 20 : ℂ)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, A θ))) : (by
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
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η) : ℝ) : ℂ) *
          Complex.exp ((-20+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        let f := fun p : ℝ × ℝ =>
          W (point η p.1) (point η p.2) *
            Complex.exp (((Real.log (N : ℝ)*(p.1+p.2) : ℝ) : ℂ)*Complex.I) *
              (∑ χ ∈ prim q, χ (-1 : ZMod q)*T q χ R η p.1*T q (star χ) R η p.2)
        let realForm := fun θ : ℝ =>
          (1-|θ|) * ∑ χ ∈ prim q,
            let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ R η θ
            let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ R η (-θ)
            (χ (-1 : ZMod q)).re*(‖x+y‖^2-‖x-y‖^2)
        (∀ χ ∈ prim q, ∀ θ : ℝ, J q N (star χ) R η θ = star (J q N χ R η (-θ))) ∧
        MeasureTheory.Integrable f ∧
        MeasureTheory.IntegrableOn realForm (Set.Icc (-1 : ℝ) 1) ∧
        (∫ p : ℝ × ℝ, f p).re/(2*Real.pi)^2 =
          (Real.exp 20/4)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm θ)) := by

  classical
  intro GRH point G P M D K m Z B T sinc w W J prim hGRH q N _ hq hN R η hR hη hη' f realForm
  have hne (χ : DirichletCharacter ℂ q) (hc : χ ∈ prim q) : χ ≠ 1 := by
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hc).2
    intro h
    subst χ
    have hh := (DirichletCharacter.isPrimitive_def _).mp hp
    rw [DirichletCharacter.conductor_one] at hh; omega
  have hJ (χ : DirichletCharacter ℂ q) (θ : ℝ) : J q N χ R η θ = WindowSymmetry.J N χ R η θ := by
    dsimp only [J,WindowSymmetry.J]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hP : (P q χ).re = WindowSymmetry.P χ := by
      dsimp [P,WindowSymmetry.P]; split <;> simp_all
    dsimp only [B,WindowSymmetry.B]; rw [hP]
    have hz : Z q χ R u = WindowSymmetry.Z χ R u := by
      dsimp [Z,m,M,point,WindowSymmetry.Z,WindowSymmetry.m,WindowSymmetry.mult,WindowSymmetry.point]
      norm_num
    rw [hz]
  have hconj (χ : DirichletCharacter ℂ q) (hc : χ ∈ prim q) (θ : ℝ) :
      J q N (star χ) R η θ = star (J q N χ R η (-θ)) := by
    rw [hJ,hJ]; exact WindowSymmetry.reflected_J N χ (hne χ hc) R η θ
  refine ⟨hconj,?_⟩
  let c (χ : DirichletCharacter ℂ q) := χ (-1 : ZMod q)
  let FF (χ : DirichletCharacter ℂ q) (p : ℝ × ℝ) :=
    W (point η p.1) (point η p.2) *
      Complex.exp ((((Real.log (N : ℝ)*(p.1+p.2) : ℝ) : ℂ))*Complex.I) *
      T q χ R η p.1*T q (star χ) R η p.2
  let AA (χ : DirichletCharacter ℂ q) (θ : ℝ) :=
    ((1-|θ|:ℝ):ℂ)*Complex.exp (-(2*(Real.pi:ℂ)*(θ:ℂ)*I))*
      J q N χ R η θ*J q N (star χ) R η θ
  apply WindowPolar.assemble (prim q) c FF AA f realForm ((2*Real.pi)^2) (Real.exp 20)
  · intro χ hc
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hc).2
    have hi : (star χ).IsPrimitive := by
      rw [MulChar.star_eq_inv]
      exact hp.inv
    exact factorization hGRH q N hq hN χ (star χ) hp hi R η hR hη hη'
  · intro p
    dsimp only [f,c,FF]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ hc; ring
  · intro θ
    dsimp only [realForm]
    rw [Complex.re_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hc
    have hcim : (c χ).im = 0 := by
      rcases χ.even_or_odd with h | h
      · change (χ (-1)).im = 0; rw [h]; rfl
      · change (χ (-1)).im = 0; rw [h]; simp
    rw [WindowPolar.twisted]
    dsimp only [AA]; rw [hconj χ hc]
    change _ = 4*(c χ * (((1-|θ|:ℝ):ℂ) * Complex.exp _ * _ * conj _)).re
    rw [show c χ * (((1-|θ|:ℝ):ℂ)*Complex.exp (-(2*(Real.pi:ℂ)*(θ:ℂ)*I))*J q N χ R η θ*conj (J q N χ R η (-θ))) =
      ((1-|θ|:ℝ):ℂ) * (c χ*(Complex.exp (-(2*(Real.pi:ℂ)*(θ:ℂ)*I))*J q N χ R η θ*conj (J q N χ R η (-θ)))) by ring,
      Complex.re_ofReal_mul, Complex.mul_re (c χ), hcim]
    change _ = 4*((1-|θ|)*((χ (-1)).re*_-0*_))
    ring
