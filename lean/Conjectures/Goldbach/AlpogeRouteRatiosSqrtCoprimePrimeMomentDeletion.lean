import Conjectures.Goldbach.AlpogeRouteRatiosSqrtCoprimePrimeMomentDeletion.BadPowers
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtCoprimePrimeMomentDeletion.Envelope

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtCoprimePrimeMomentDeletion : (by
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
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    ∀ (q N j : ℕ) [NeZero q], 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q) (η θ : ℝ), 0 < η → η ≤ 1/16 →
        let p : ℝ := (j : ℝ)+1/2
        let L : ℝ := 1+Real.log (N : ℝ)
        let removed := fun n : ℕ =>
          if N.Coprime n then 0 else coeff q N j χ η θ n
        Summable (fun n => ‖removed n‖) ∧
        (∑' n : ℕ, ‖removed n‖) ≤
          4*L^2*Real.log (N : ℝ)/Real.sqrt (N : ℝ)*(p/(83*Real.exp 1))^p) := by
  classical
  intro GRH point G P M D ker m Z B T sinc w W J K actual coeff q N j inst hN χ η θ hη₀ hη p L removed
  have hNpos : 0 < N := by omega
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let C := (p/(83*Real.exp 1))^p/Real.sqrt N
  have hC : 0 ≤ C := by dsimp [C,p]; positivity
  have hb := CoprimeDeletion.partial_bound N
  have hs := summable_of_sum_range_le (CoprimeDeletion.badWeight_nonneg N) (fun K => hb K hN)
  have hsum := Real.tsum_le_of_sum_range_le (CoprimeDeletion.badWeight_nonneg N) (fun K => hb K hN)
  have hpt (n : ℕ) : ‖removed n‖ ≤ C * CoprimeDeletion.badWeight N n := by
    by_cases hc : N.Coprime n
    · change ‖if N.Coprime n then (0:ℂ) else _‖ ≤ C * (if n.Coprime N then (0:ℝ) else _)
      rw [if_pos hc, if_pos hc.symm, norm_zero, mul_zero]
    · have hc' : ¬ n.Coprime N := fun h => hc h.symm
      by_cases hn : n = 0
      · subst n
        simp [removed, coeff, hc, CoprimeDeletion.badWeight, hc']
      · have h := CoprimeDeletion.term q N j n χ η θ (Nat.pos_of_ne_zero hn) hNpos hη
        simpa [removed, hc, coeff, hn, C, p, CoprimeDeletion.badWeight, hc',
          Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.ee,
          div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hdom := hs.mul_left C
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hdom
  refine ⟨hnorm, (hnorm.tsum_le_tsum hpt hdom).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hsum hC).trans
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hbound : 2*(1+Real.log N) ≤ 4*L^2 := by change 2*L ≤ 4*L^2; nlinarith [sq_nonneg (L-1)]
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hl) hC
  dsimp [C] at ha ⊢
  convert ha using 1 <;> ring
