import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedWeightedMomentPlancherel.Energy
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Basic

open MeasureTheory Set WeightedMoment84

namespace WeightedMoment84
noncomputable section
/- 有限零点展开沿用 cb71e952 的 ConcentratedEtaNormalizedMomentLipschitz 中的证明。 -/
private theorem window_bounds {q : ℕ} [NeZero q] (hq : 3≤q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (R η : ℝ) (he : 0<η) (he' : η≤1/16) :
    let a : ℂ := if χ (-1 : ZMod q)=1 then 0 else 1
    let m := fun γ : ℝ => if χ.completedLFunction (WindowKernel.point 0 γ)=0 ∧ |γ|≤R then
      (analyticOrderAt χ.completedLFunction (WindowKernel.point 0 γ)).toNat else 0
    let z := fun u : ℝ => ∑' γ : ℝ, (m γ:ℂ)*ZeroLaplace.wave γ u
    let b := fun u : ℝ => (ZeroLaplace.gap η u:ℂ)*z u +
      (ZeroLaplace.density (1/2+a.re+η) (3+a.re) u:ℂ)
    Measurable b ∧ ∃ k : ℝ, ∀ u>0, ‖b u‖≤k := by
  classical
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

  change Measurable (fun u => (ZeroLaplace.gap η u:ℂ)*z u +
    (ZeroLaplace.density (1/2+a.re+η) (3+a.re) u:ℂ)) ∧ _
  constructor
  · unfold ZeroLaplace.gap ZeroLaplace.density
    fun_prop
  · refine ⟨k+5/4,?_⟩
    intro u hu
    have hgap : |ZeroLaplace.gap η u|≤1 := by
      unfold ZeroLaplace.gap
      have hh : -(5/2:ℝ)*u ≤ -η*u := by nlinarith [mul_nonneg (show 0≤5/2-η by linarith) hu.le]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh))]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hu.le))
    have hd := ZeroLaplace.density_le (b:=1/2+a.re+η) (d:=3+a.re) hu (by linarith) (by linarith)
    have hexp : Real.exp (-(1/2+a.re+η)*u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
    change ‖(ZeroLaplace.gap η u:ℂ)*z u + (ZeroLaplace.density (1/2+a.re+η) (3+a.re) u:ℂ)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd.1]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hgap).trans (hbound u))
      (hd.2.trans (by linarith))
end
end WeightedMoment84

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedWeightedMomentPlancherel : (by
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
    let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
    let wj := fun (ρ : ℝ) (j : ℕ) =>
      (Nat.choose 64 j : ℝ)*ρ^(2*(j : ℝ)-64)
    let avg := fun (f : ℝ → ℂ) =>
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖f θ‖^2
    let profile := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (R η x : ℝ) =>
      B q χ R η (Real.log ((N : ℝ)*x)) *
        ((((N : ℝ)*x)^η*Real.exp (-84*x) : ℝ) : ℂ)
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive → ψ.IsPrimitive →
      ∀ (R η ρ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → 0 < ρ →
        let f := fun x : ℝ => profile q N χ R η x-profile q N ψ R η x
        (∑ j ∈ Finset.range 65, wj ρ j*
          (∫ θ : ℝ, ‖Jn q N χ j R η θ-Jn q N ψ j R η θ‖^2)) =
        ρ^(-64 : ℝ)*(∫ x : ℝ in Set.Ioi (1/(N : ℝ)),
          (1+(ρ*x)^2)^64*‖f x‖^2)) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J Jn weight avg profile' _ q N _ hq hN χ ψ hp hs R η ρ _ he he' hr
  let b := B q χ R η
  let c := B q ψ R η
  have hb : Measurable b ∧ ∃ k : ℝ, ∀ u>0, ‖b u‖≤k :=
    WeightedMoment84.window_bounds hq χ hp R η he he'
  have hc : Measurable c ∧ ∃ k : ℝ, ∀ u>0, ‖c u‖≤k :=
    WeightedMoment84.window_bounds hq ψ hs R η he he'
  obtain ⟨k,hk⟩ := hb.2
  obtain ⟨l,hl⟩ := hc.2
  exact energy (n:=(N:ℝ)) (by exact_mod_cast (show 0<N by omega)) he.le hr b c hb.1 hc.1 hk hl
