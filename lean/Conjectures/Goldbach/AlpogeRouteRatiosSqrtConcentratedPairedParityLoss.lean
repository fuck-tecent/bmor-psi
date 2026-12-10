import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss.Pointwise
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss.Integral
open Finset MeasureTheory ConcentratedPairedLoss
set_option maxHeartbeats 700000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss : (by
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
    let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
      ∀ (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)),
        (∀ v ∈ pairs, ∀ w ∈ pairs, v.1 = w.1 ∨ v.2 = w.2 → v = w) →
        (∀ v ∈ pairs, v.1 ∈ prim q ∧ v.2 ∈ prim q ∧
          v.1 (-1 : ZMod q) = 1 ∧ v.2 (-1 : ZMod q) = -1) →
        let rest := (prim q \ pairs.image Prod.fst) \ pairs.image Prod.snd
        ∀ (A : DirichletCharacter ℂ q → ℕ → ℝ)
          (D : (DirichletCharacter ℂ q × DirichletCharacter ℂ q) → ℕ → ℝ),
          (∀ χ ∈ prim q, ∀ j ≤ 64, ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
            ‖Jn q N χ j R η θ‖ ≤ A χ j) →
          (∀ v ∈ pairs, ∀ j ≤ 64, ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
            ‖Jn q N v.1 j R η θ-Jn q N v.2 j R η θ‖ ≤ D v j) →
          let loss :=
            (∑ v ∈ pairs, ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*
              D v j*(A v.1 (64-j)+A v.2 (64-j))) +
            (∑ χ ∈ rest, ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*
              A χ j*A χ (64-j))
          0 ≤ 4*loss+(N : ℝ)^(2*η)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm q N R η θ)) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J prim realForm Jn hg q N inst hq hN R η hR he he'
    pairs hu hm rest A dist hA hD loss
  let c := (N:ℝ)^η
  have hscale : (N:ℝ)^(2*η) = c^2 := by
    dsimp only [c]
    rw [two_mul,Real.rpow_add (by exact_mod_cast (by omega : 0<N))];ring
  have zero_mem : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hA0 (i) (hi : i ∈ prim q) (j) (hj : j ≤ 64) : 0 ≤ A i j :=
    (norm_nonneg _).trans (hA i hi j hj 0 zero_mem)
  have hD0 (v) (hv : v ∈ pairs) (j) (hj : j ≤ 64) : 0 ≤ dist v j :=
    (norm_nonneg _).trans (hD v hv j hj 0 zero_mem)
  have hL : 0≤loss := by
    dsimp only [loss]
    apply add_nonneg
    · apply sum_nonneg; intro v hv
      apply sum_nonneg; intro j hj
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD0 v hv j (mem_range_succ_iff.mp hj)))
        (add_nonneg (hA0 _ (hm v hv).1 _ (Nat.sub_le _ _)) (hA0 _ (hm v hv).2.1 _ (Nat.sub_le _ _)))
    · apply sum_nonneg; intro i hi
      have hp : i ∈ prim q := (mem_sdiff.mp (mem_sdiff.mp hi).1).1
      apply sum_nonneg; intro j hj
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 i hp j (mem_range_succ_iff.mp hj)))
        (hA0 i hp _ (Nat.sub_le _ _))
  rw [hscale]
  apply integrate_loss _ _ _ hL
  intro θ hθ
  let a := Complex.exp (-((Real.pi*θ:ℝ):ℂ)*Complex.I)
  let b := Complex.exp (((Real.pi*θ:ℝ):ℂ)*Complex.I)
  apply pointwise (prim q) pairs (fun i => (i (-1:ZMod q)).re)
    (fun i j t => J q N i j R η t) c A dist a b θ
  · simp [a,Complex.norm_exp]
  · simp [b,Complex.norm_exp]
  · exact hθ
  · intro i _
    rcases i.even_or_odd with hi|hi
    · change i (-1:ZMod q) = 1 at hi
      simp [hi]
    · change i (-1:ZMod q) = -1 at hi
      simp [hi]
  · exact hu
  · intro v hv
    obtain ⟨h1,h2,h3,h4⟩ := hm v hv
    exact ⟨h1,h2,by simp [h3],by simp [h4]⟩
  · exact hA
  · exact hD

