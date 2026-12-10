import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Bound

open AnchoredDecay

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay : (by
  classical
  exact
    let C := fun (N j : ℕ) (η : ℝ) =>
      let p : ℝ := 1+η+(j : ℝ)
      let A : ℝ := p+5/2
      (5/2-η)*(1/(N : ℝ))^p*Real.exp (-84/(N : ℝ)) +
        2*Real.Gamma p/(84 : ℝ)^p*
          (A^2+(2*A+1)*91*p/84+91^2*p*(p+1)/84^2)
    ∀ (N j : ℕ) (η θ γ : ℝ), 2 ≤ N → j ≤ 64 →
      0 < η → η ≤ 1/16 → |θ| ≤ 1 → γ ≠ 0 →
      let f := fun u : ℝ =>
        let x := Real.exp u/(N : ℝ)
        let p : ℝ := 1+η+(j : ℝ)
        (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*x^p : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ)) *
          Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
      MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
      ‖∫ u : ℝ in Set.Ioi (0 : ℝ), f u‖ ≤ C N j η/γ^2) := by
  dsimp only
  intro N j η θ γ hN _ he he' ht hγ
  let p := 1+η+(j:ℝ)
  have hx : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := by dsimp [p];positivity
  let g := fun u => atom N p η θ u - atom N p (5/2) θ u
  have hw (u : ℝ) : g u =
      (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N:ℝ))^p:ℝ):ℂ) *
      Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*((Real.exp u/(N:ℝ):ℝ):ℂ)) := by
    dsimp only [g]
    rw [split_atom hx,split_atom hx]
    unfold X c
    push_cast;ring
  have v := result (N:=(N:ℝ)) (p:=p) hx hp he he' ht hγ
  change MeasureTheory.IntegrableOn (fun u => g u*osc γ u) _ ∧ ‖FT γ g‖ ≤ _ at v
  unfold FT at v
  simp_rw [hw] at v
  simpa only [mass,p,osc,mul_div_assoc] using v
