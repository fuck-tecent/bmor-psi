import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity.Factorization
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Symmetry
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Polar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Aggregate

/-!
Conjugation symmetry and polarization reduction for the concentrated parity energy identity.
Reuses `AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity` (which builds on Levent Alpoge's public
Dirichlet zero-count formalization `GmDirichletZeroCount`, blob `e8e5b889`,
`DirichletCountIdentity.mem_dirZeros_iff` and `GammaSolution.digamma_eq_gaussSum`) and
`WindowSymmetry.reflected_B`, `WindowPolar.twisted`, `WindowPolar.assemble` from
`AlpogeRouteRatiosSqrtZeroWindowParityEnergy`.
-/

namespace ConcentratedParityEnergy

open Complex Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

private def Jconc {q : ℕ} [NeZero q] (N : ℕ) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (R η θ : ℝ) : ℂ :=
  ∫ u : ℝ in Set.Ioi 0,
    let x := Real.exp u / (N : ℝ)
    WindowSymmetry.B χ R η u * ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))

private lemma reflected_Jconc {q : ℕ} [NeZero q] (N : ℕ) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (j : ℕ) (R η θ : ℝ) :
    Jconc N (star χ) j R η θ = conj (Jconc N χ j R η (-θ)) := by
  unfold Jconc
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp [WindowSymmetry.reflected_B χ hχ, ← Complex.exp_conj, map_ofNat]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem main_proof : (by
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
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        let f := fun p : ℝ × ℝ =>
          W (point η p.1) (point η p.2) *
            Complex.exp (((Real.log (N : ℝ)*(p.1+p.2) : ℝ) : ℂ)*Complex.I) *
              (∑ χ ∈ prim q, χ (-1 : ZMod q)*T q χ R η p.1*T q (star χ) R η p.2)
        MeasureTheory.Integrable f ∧
        MeasureTheory.IntegrableOn (realForm q N R η) (Set.Icc (-1 : ℝ) 1) ∧
        (∫ p : ℝ × ℝ, f p).re/(2*Real.pi)^2 =
          (Real.exp 84/4)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm q N R η θ)) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J prim realForm hGRH q N _ hq hN R η hR hη hη' f
  have hLap := Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity hGRH
  have hsinc : sinc = ConcentratedKernel.selSinc := by
    funext x
    by_cases hx : x = 1 <;> simp [sinc, ConcentratedKernel.selSinc, hx]
  have hw : w = ConcentratedKernel.selW := by
    funext x
    simp [w, ConcentratedKernel.selW, hsinc]
  have hW : W = ConcentratedKernel.Wfn := by
    funext s t
    simp [W, ConcentratedKernel.Wfn, hw]
  have hne (χ : DirichletCharacter ℂ q) (hc : χ ∈ prim q) : χ ≠ 1 := by
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hc).2
    intro h
    subst χ
    have hh := (DirichletCharacter.isPrimitive_def _).mp hp
    rw [DirichletCharacter.conductor_one] at hh
    omega
  have hJ (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) :
      J q N χ j R η θ = Jconc N χ j R η θ := by
    dsimp only [J, Jconc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have hP : (P q χ).re = WindowSymmetry.P χ := by
      dsimp [P, WindowSymmetry.P]
      split <;> simp_all
    dsimp only [B, WindowSymmetry.B]
    rw [hP]
    have hz : Z q χ R u = WindowSymmetry.Z χ R u := by
      dsimp [Z, m, M, point, WindowSymmetry.Z, WindowSymmetry.m, WindowSymmetry.mult,
        WindowSymmetry.point]
      norm_num
    rw [hz]
  have hconj (χ : DirichletCharacter ℂ q) (hc : χ ∈ prim q) (j : ℕ) (θ : ℝ) :
      J q N (star χ) j R η θ = conj (J q N χ j R η (-θ)) := by
    rw [hJ, hJ]
    exact reflected_Jconc N χ (hne χ hc) j R η θ
  let c (χ : DirichletCharacter ℂ q) : ℂ := χ (-1 : ZMod q)
  let FF (χ : DirichletCharacter ℂ q) (p : ℝ × ℝ) : ℂ :=
    W (point η p.1) (point η p.2) *
      Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
      T q χ R η p.1 * T q (star χ) R η p.2
  let AA (χ : DirichletCharacter ℂ q) (θ : ℝ) : ℂ :=
    ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
      ∑ j ∈ Finset.range 65,
        ((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ
  apply WindowPolar.assemble (prim q) c FF AA f (realForm q N R η) ((2 * Real.pi) ^ 2) (Real.exp 84)
  · intro χ hc
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hc).2
    have hi : (star χ).IsPrimitive := by
      rw [MulChar.star_eq_inv]
      exact hp.inv
    have hLapχ := hLap q hq χ hp R η hR hη hη'
    have hLapχ' := hLap q hq (star χ) hi R η hR hη hη'
    have hfac := analytic_triangular_factorization hN hη hη' hLapχ.1 hLapχ'.1 hLapχ.2.2 hLapχ'.2.2
    have hFF : FF χ = fun p : ℝ × ℝ =>
        ConcentratedKernel.Wfn
          (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * I)
          (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * I) *
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) *
        T q χ R η p.1 * T q (star χ) R η p.2 := by
      funext p
      dsimp only [FF, point]
      rw [hW]
    rw [hFF]
    exact hfac
  · intro p
    dsimp only [f, c, FF]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  · intro θ
    dsimp only [realForm]
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hc => ?_
    have hcim : (c χ).im = 0 := by
      rcases χ.even_or_odd with h | h
      · change (χ (-1)).im = 0; rw [h]; rfl
      · change (χ (-1)).im = 0; rw [h]; simp
    have hinner :
        (∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) * J q N χ j R η θ
          let y := Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) * J q N χ (64 - j) R η (-θ)
          (Nat.choose 64 j : ℝ) * (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2)) =
        4 * (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
          ∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ).re := by
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [WindowPolar.twisted, ← hconj χ hc (64 - j) θ]
      have hre :
          (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
            (((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ)).re =
          (Nat.choose 64 j : ℝ) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
              J q N χ j R η θ * J q N (star χ) (64 - j) R η θ).re := by
        rw [show Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
              (((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ) =
            ((Nat.choose 64 j : ℝ) : ℂ) *
              (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
                J q N χ j R η θ * J q N (star χ) (64 - j) R η θ) by ring,
          Complex.re_ofReal_mul]
      rw [hre]
      ring
    rw [hinner]
    dsimp only [AA]
    set S : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
      ∑ j ∈ Finset.range 65,
        ((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ
    have hrew :
        c χ * (((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
          ∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) * J q N χ j R η θ * J q N (star χ) (64 - j) R η θ) =
        ((1 - |θ| : ℝ) : ℂ) * (c χ * S) := by
      dsimp only [S]
      ring
    rw [hrew, Complex.re_ofReal_mul, Complex.mul_re (c χ) S, hcim]
    change (1 - |θ|) * ((χ (-1 : ZMod q)).re * (4 * S.re)) =
      4 * ((1 - |θ|) * ((χ (-1 : ZMod q)).re * S.re - 0 * S.im))
    ring

end
end ConcentratedParityEnergy
