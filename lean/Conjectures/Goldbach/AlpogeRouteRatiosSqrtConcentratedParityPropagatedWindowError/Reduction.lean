import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Sum
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Continuity
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.DirichletCharacter.Bounds
namespace WindowPropagation
noncomputable section
def DirectTail : Prop := by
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
    let C := fun (N j : ℕ) (η : ℝ) =>
      let p : ℝ := 1+η+(j : ℝ)
      let A : ℝ := p+5/2
      (5/2-η)*(1/(N : ℝ))^p*Real.exp (-84/(N : ℝ)) +
        2*Real.Gamma p/(84 : ℝ)^p*
          (A^2+(2*A+1)*91*p/84+91^2*p*(p+1)/84^2)
    GRH → ∀ (q N j : ℕ) [NeZero q],
      3 ≤ q → 2 ≤ N → j ≤ 64 →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (η θ R S : ℝ), 0 < η → η ≤ 1/16 → |θ| ≤ 1 → 2 ≤ R → R ≤ S →
        ‖J q N χ j S η θ-J q N χ j R η θ‖ ≤
          C N j η*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2)
def Propagated : Prop := by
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
              (2*δ (64-j)*A χ j+δ j*δ (64-j))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem propagate (tail : DirectTail) : Propagated := by
  classical
  unfold Propagated
  intro GRH point G P M D K m Z B T sinc w W J prim realForm C hgrh q N inst hq hN η R S hη hη' hR hS δ A energyAt
  let rot := fun θ : ℝ => Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)
  have hn (t : ℝ) : ‖rot t‖ = 1 := by
    simpa only [rot, Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(Real.pi*t))
  let F := fun (U : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) => rot θ * J q N χ j U η θ
  have hcont (U : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) : Continuous (F U χ j) := by
    apply Continuous.mul
    · change Continuous (fun θ : ℝ => Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)); fun_prop
    · exact actual_continuous _ (fun u => Real.exp u/(N:ℝ)) (by fun_prop)
  have hd (χ : DirichletCharacter ℂ q) (hc : χ ∈ prim q) (j : ℕ) (hj : j ≤ 64) (t : ℝ) (ht : t ∈ window) :
      ‖F S χ j t - F R χ j t‖ ≤ δ j := by
    dsimp only [F]; rw [←mul_sub,norm_mul,hn,one_mul]
    exact tail hgrh q N j hq hN hj χ (Finset.mem_filter.mp hc).2 η t R S hη hη' (abs_le.mpr ht) hR hS
  have he (U : ℝ) : energyAt U = total (prim q) (fun χ => (χ (-1 : ZMod q)).re) (F U) := by
    unfold energyAt total
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only [realForm,F,rot,polar,coeff,tent]
    simp only [mul_neg,Complex.ofReal_neg,neg_neg]
  have hm (χ : DirichletCharacter ℂ q) (j : ℕ) : mass (F R χ j) = A χ j := by
    unfold mass A
    simp only [F,norm_mul,hn,one_mul,window,tent]
  rw [he,he]
  simpa only [hm,coeff] using total_bound (prim q) (fun χ => (χ (-1 : ZMod q)).re)
    (fun χ _ => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
    (F R) (F S) (hcont R) (hcont S) δ hd
end
end WindowPropagation



