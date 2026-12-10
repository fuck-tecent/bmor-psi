import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Outside

open TruncatedExterior AnchorExteriorMoment MeasureTheory Finset

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior : (by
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
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let term := fun (q : ℕ) [NeZero q] (R η : ℝ) =>
      ∫ p : ℝ × ℝ in {p | H q < |p.1| ∨ H q < |p.2|},
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q)*T q χ R η p.1*T q (star χ) R η p.2)‖
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ R : ℕ → ℝ, (∀ q, 0 ≤ R q) →
      ∀ N : ℕ, 4000000000000000000 ≤ N →
        (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
          (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
            if hq : q = 0 then 0 else @term q ⟨hq⟩ (R q) η) ≤ (2 : ℝ)^(-90 : ℝ)/η^2) := by
  classical
  dsimp only
  intro hg η he he' R _ N hN
  let term (q : ℕ) := if h : q=0 then (0:ℝ) else
    ∫ p in outside (height q), @integ q ⟨h⟩ (R q) η p
  let D := N.divisors.filter (fun q => 25≤q)
  let C := 64/((2:ℝ)^100*η^2)
  change (N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2) * (∑ q ∈ D, term q) ≤ _
  have hn : 0 ≤ C := by dsimp [C]; positivity
  have hs : (∑ q ∈ D, term q) ≤ C*2 := by
    calc
      _ ≤ ∑ q ∈ D,C*((q:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro q hq
        have hq' : 25 ≤ q := (mem_filter.mp hq).2
        haveI : NeZero q := ⟨by omega⟩
        dsimp only [term]
        rw [dif_neg (NeZero.ne q)]
        exact (tail hg (q:=q) (by omega) (R q) η he he').trans_eq (by dsimp [C]; ring)
      _ = C*∑ q ∈ D,((q:ℝ)^2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hn
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => ((q:ℝ)^2)⁻¹)
          (t:=N.divisors.filter (fun q => 3≤q)) ?_ (fun q _ _ => by positivity)) (ShortCutConductor.inv_sq_sum N (by omega))
        intro q hq
        have hh := mem_filter.mp hq
        exact mem_filter.mpr ⟨hh.1,by omega⟩
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (AnchorExterior.normal hN he') (by positivity : 0 ≤ C*2)).trans
  dsimp [C]
  rw [show (-90:ℝ) = -(90:ℕ) by norm_num, Real.rpow_neg (by norm_num),Real.rpow_natCast]
  field_simp
  norm_num
