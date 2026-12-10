import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerRhOfftarget.Budget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerOfftargetBudget
import Conjectures.Goldbach.RhSchoenfeldPsi
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerRhOfftarget : (by
  classical
  exact
    let sincWeight := fun (r : ℝ) => Real.sinc (Real.pi*(r-1))^2
    let radial := fun (r : ℝ) => r^66*Real.exp (84*(1-r))*sincWeight r/4
    let Λ := ArithmeticFunction.vonMangoldt
    let pairMass := fun (s : ℕ) => ∑ n ∈ Finset.range (s+1), Λ n*Λ (s-n)
    let weight := fun (N n m : ℕ) (η : ℝ) =>
      let x := (n : ℝ)/(N : ℝ)
      let y := (m : ℝ)/(N : ℝ)
      let r := x+y
      let anchor := fun t : ℕ => if t = 0 then (0 : ℝ) else 1-(t : ℝ)^(η-5/2)
      Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*sincWeight r*
        Λ n*Λ m*anchor n*anchor m
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ (N : ℕ), 4000000000000000000 ≤ N → 4 ∣ N → Real.log (N : ℝ) ≤ 49 →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      let d := N/2
      let off := fun p : ℕ × ℕ =>
        if d ∣ p.1+p.2 ∧ p.1+p.2 ≠ N ∧ N.Coprime (p.1*p.2)
          then weight N p.1 p.2 η else 0
      Summable off ∧
        ((d.totient : ℝ)/((N : ℝ)*(N.totient : ℝ)))*(∑' p : ℕ × ℕ, off p) ≤ 1/8) := by
  intro sw radial vm pairMass weight hRH N hN h4 hl η hη hη' d off
  have hd : 2*d=N := by dsimp only [d];omega
  have H := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerOfftargetBudget N (by omega) h4 η 50 hη hη' (by norm_num)
    (fun k hk _ => DyadicTopRH.pair_bound (Conjectures.Goldbach.RhSchoenfeldPsi hRH) N d k hN hd hk hl)
  exact ⟨H.1, H.2.trans (by norm_num)⟩
