import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Mass
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Scalar
open ConcAnchorBudget MeasureTheory
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s/χ.LFunction s
    let pairs := fun (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*D q χ (s+α)*D q (star χ) (t+β)
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N →
      let α := 5/2-η
      let f := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t *
          (pairs q α 0 s t+pairs q 0 α s t-pairs q α α s t)
      ‖(∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else ∫ p : ℝ × ℝ, @f q ⟨hq⟩ p) /
        (((N : ℝ)*(N.totient : ℝ)*(2*Real.pi)^2 : ℝ) : ℂ)‖ ≤ 1/2048) := by
  intro GRH sinc w W line D pairs hg η he he' N hN α f
  have hN0 : 0<N := by omega
  have hR : (0:ℝ)<N := by exact_mod_cast hN0
  have ht : (0:ℝ)<N.totient := by exact_mod_cast Nat.totient_pos.mpr hN0
  have ha : 0 ≤ α := by dsimp only [α]; linarith
  have hi := invert hg (by omega : 2≤N) he he'
  have h1 := left_mass hN0 he' (β:=0) le_rfl
  have h2 := right_mass hN0 he' (β:=0) le_rfl
  have h3 := left_mass hN0 he' ha
  have hcomb : ‖combined N η / piSq‖ ≤ 3*cap N := by
    rw [hi]
    have hh := norm_add_le (mass N α 0) (mass N 0 α)
    have hh' := norm_sub_le (mass N α 0+mass N 0 α) (mass N α α)
    change ‖mass N α 0 + mass N 0 α - mass N α α‖ ≤ _
    linarith only [hh,hh',h1,h2,h3]
  change ‖combined N η / ((((N:ℝ)*N.totient*(2*Real.pi)^2:ℝ):ℂ))‖ ≤ _
  have heq : combined N η / ((((N:ℝ)*N.totient*(2*Real.pi)^2:ℝ):ℂ)) =
      (combined N η/piSq)/((((N:ℝ)*N.totient:ℝ):ℂ)) := by
    rw [div_div,Complex.ofReal_mul]; unfold piSq; ring
  rw [heq,norm_div,Complex.norm_of_nonneg (mul_nonneg hR.le ht.le)]
  exact (div_le_div_of_nonneg_right hcomb (mul_nonneg hR.le ht.le)).trans (scalar hN)
