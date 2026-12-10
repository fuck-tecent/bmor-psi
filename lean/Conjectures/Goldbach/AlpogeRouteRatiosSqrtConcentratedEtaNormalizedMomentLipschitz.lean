import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaNormalizedMomentLipschitz.Bounds
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow

open MeasureTheory Set EtaMoment

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaNormalizedMomentLipschitz : (by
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
    let mass := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℝ)
    let amp := fun (j : ℕ) (k : ℝ) =>
      (k+5/4)*(j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let slope := fun (j : ℕ) (k : ℝ) =>
      let p : ℕ := j+1
      ((p : ℝ)/(84*Real.exp 1))^p*(k+2)/4
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (R θ η ξ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → 0 < ξ → ξ ≤ 1/16 →
        let Jn := fun u : ℝ => (((N : ℝ)^u : ℝ) : ℂ)*J q N χ j R u θ
        let k := mass q χ R
        ‖Jn η‖ ≤ amp j k ∧
        ‖Jn η-Jn ξ‖ ≤ slope j k*|η-ξ|) := by
  classical
  dsimp only
  intro _ q N j _ hq hN χ hp R θ η ξ _ he he' hx hx'
  let a : ℂ := if χ (-1 : ZMod q)=1 then 0 else 1
  have ha : 0≤a.re := by unfold a;split <;> simp
  let g : Set ℝ := {γ | χ.completedLFunction (WindowKernel.point 0 γ)=0 ∧ |γ|≤R}
  let m := fun γ : ℝ => if γ ∈ g then (analyticOrderAt χ.completedLFunction (WindowKernel.point 0 γ)).toNat else 0
  let z := fun u : ℝ => ∑' γ : ℝ, (m γ:ℂ)*ZeroLaplace.wave γ u
  let k : ℝ := ∑' γ : ℝ, (m γ:ℝ)
  have hc : χ ≠ 1 := by
    intro e
    rw [e,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hp
    omega
  have hf : g.Finite := by simpa only [g,WindowKernel.point,sub_zero] using WindowFinite.finite χ hc 0 R
  let T := hf.toFinset
  have hoff (γ : ℝ) (hn : γ ∉ T) : m γ = 0 := ite_eq_right (fun h => hn (hf.mem_toFinset.mpr h))
  have hz (u : ℝ) : z u = ∑ γ ∈ T, (m γ:ℂ)*ZeroLaplace.wave γ u :=
    tsum_eq_sum (fun γ hn => by simp [hoff γ hn])
  have hk : k = ∑ γ ∈ T, (m γ:ℝ) := tsum_eq_sum (fun γ hn => by simp [hoff γ hn])
  have hmeas : Measurable z := by
    simp_rw [show z = fun u => ∑ γ ∈ T, (m γ:ℂ)*ZeroLaplace.wave γ u from funext hz]
    unfold ZeroLaplace.wave;fun_prop
  have hbound (u : ℝ) : ‖z u‖≤k := by
    rw [hz,hk]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,Complex.norm_natCast,ZeroLaplace.wave_norm,mul_one])
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh := bounds (θ:=θ) j hN₀ ha he he' hx hx' z hmeas hbound
  simp only [J,weight,a,z,k,m,g,Set.mem_setOf_eq,WindowKernel.point,ZeroLaplace.wave,ZeroLaplace.gap,
    ZeroLaplace.density,AnchoredDecay.X,AnchoredDecay.c,mul_assoc] at hh ⊢
  convert! hh using 1
