import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Symmetry
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy.Polar

open Complex Finset MeasureTheory Set
open scoped ComplexConjugate

namespace CosineSineSpectrum
private theorem pair (a b c d t : ℂ) :
    (t*a*d).re+(t*b*c).re = 2*(t*((a+b)/2*((c+d)/2)+(a-b)/(2*I)*((c-d)/(2*I)))).re := by
  have h : t*a*d+t*b*c = 2*(t*((a+b)/2*((c+d)/2)+(a-b)/(2*I)*((c-d)/(2*I)))) := by
    field_simp [Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  simpa only [two_mul,add_re] using congrArg Complex.re h

end CosineSineSpectrum
open CosineSineSpectrum

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineSpectrum : (by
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
    let Cmom := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (J q N χ j R η θ+J q N (star χ) j R η θ)/2
    let Smom := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (J q N χ j R η θ-J q N (star χ) j R η θ)/(2*Complex.I)
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η θ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        realForm q N R η θ =
          4*(1-|θ|)*∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
            ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*
              (Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
                (Cmom q N χ j R η θ*Cmom q N χ (64-j) R η θ+
                 Smom q N χ j R η θ*Smom q N χ (64-j) R η θ)).re) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J prim realForm Cmom Smom _ q N _ hq _ R η θ _ _ _
  have hne (χ : DirichletCharacter ℂ q) (h : χ ∈ prim q) : χ ≠ 1 := by
    have hp : χ.IsPrimitive := (mem_filter.mp h).2
    intro e
    rw [e,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hp
    omega
  -- 沿用 ZeroWindowParityEnergy/Reduce.lean 的窗口定义对齐，以及 Polar.twisted 的极化公式。
  have hB (χ : DirichletCharacter ℂ q) (u : ℝ) : B q χ R η u = WindowSymmetry.B χ R η u := by
    have hP : (P q χ).re = WindowSymmetry.P χ := by
      dsimp [P,WindowSymmetry.P];split <;> simp_all
    dsimp only [B,WindowSymmetry.B]; rw [hP]
    have hz : Z q χ R u = WindowSymmetry.Z χ R u := by
      dsimp [Z,m,M,point,WindowSymmetry.Z,WindowSymmetry.m,WindowSymmetry.mult,WindowSymmetry.point]
      norm_num
    rw [hz]
  have hJ (χ : DirichletCharacter ℂ q) (h : χ ∈ prim q) (j : ℕ) :
      J q N (star χ) j R η θ = conj (J q N χ j R η (-θ)) := by
    dsimp only [J]
    rw [← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp [hB,WindowSymmetry.reflected_B χ (hne χ h),← Complex.exp_conj,map_ofNat]
  let t := Complex.exp (-(2*(Real.pi:ℂ)*(θ:ℂ)*I))
  let v (χ : DirichletCharacter ℂ q) (j : ℕ) := J q N χ j R η θ
  let parity (χ : DirichletCharacter ℂ q) := (χ (-1:ZMod q)).re
  let l (χ : DirichletCharacter ℂ q) := parity χ *
    ∑ j ∈ range 65, (Nat.choose 64 j:ℝ)*(t*v χ j*v (star χ) (64-j)).re
  let r (χ : DirichletCharacter ℂ q) := parity χ *
    ∑ j ∈ range 65, (Nat.choose 64 j:ℝ)*(t*(Cmom q N χ j R η θ*Cmom q N χ (64-j) R η θ+
      Smom q N χ j R η θ*Smom q N χ (64-j) R η θ)).re
  have hs (χ : DirichletCharacter ℂ q) (h : χ ∈ prim q) : star χ ∈ prim q := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [MulChar.star_eq_inv]
    exact (show χ.IsPrimitive from (mem_filter.mp h).2).inv
  have hsum : (∑ χ ∈ prim q, l (star χ)) = ∑ χ ∈ prim q, l χ := by
    apply sum_bij (fun χ _ => star χ)
    · exact hs
    · intro a _ b _ hab;simpa using congrArg star hab
    · intro χ h;exact ⟨star χ,hs χ h,star_star χ⟩
    · intro χ _;rfl
  have hp (χ : DirichletCharacter ℂ q) : l χ+l (star χ) = 2*r χ := by
    have hw : parity (star χ) = parity χ := by simp [parity,MulChar.star_apply]
    dsimp only [l,r]
    rw [hw,← mul_add,← Finset.sum_add_distrib,mul_left_comm]
    apply congrArg (parity χ * ·)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [star_star,← mul_add,mul_left_comm]
    apply congrArg ((Nat.choose 64 j:ℝ) * ·)
    exact pair _ _ _ _ _
  have hlr : (∑ χ ∈ prim q,l χ) = ∑ χ ∈ prim q,r χ := by
    have he := Finset.sum_congr (s₁:=prim q) rfl (fun χ _ => hp χ)
    rw [Finset.sum_add_distrib,hsum,← Finset.mul_sum] at he
    linarith
  have hform : realForm q N R η θ = (1-|θ|)*(4*(∑ χ ∈ prim q,l χ)) := by
    dsimp only [realForm]
    apply congrArg ((1-|θ|) * ·)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro χ h
    dsimp only [l,parity]
    rw [mul_left_comm]
    apply congrArg ((χ (-1:ZMod q)).re * ·)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [WindowPolar.twisted,← hJ χ h]
    dsimp [t,v];ring
  have hphase : Complex.exp (-((2*Real.pi*θ:ℝ):ℂ)*I) = t := by
    dsimp [t];push_cast;ring_nf
  rw [hform,hlr,hphase]
  change (1-|θ|)*(4*(∑ χ ∈ prim q,r χ)) = 4*(1-|θ|)*(∑ χ ∈ prim q,r χ)
  ring
