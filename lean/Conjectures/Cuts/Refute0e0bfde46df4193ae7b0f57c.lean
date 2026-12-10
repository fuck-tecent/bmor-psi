import Mathlib
import Main
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledFixedResidualObstruction

-- RH uses Main.riemannHypothesis (pinned Alpöge–Claude GRH source in this checkout).

theorem Conjectures.Cuts.Refute0e0bfde46df4193ae7b0f57c : ¬ (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      ∃ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ -(3/4 : ℝ) ≤ remaining N η) := by
  classical
  intro claim
  have rh : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs h1 hz
    have ht : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n,rfl⟩
      simp at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (ne_of_gt hs) (riemannHypothesis s hz ht h1)
  have ap (Q : ℕ) [NeZero Q] (r : (ZMod Q)ˣ) :
      Filter.Tendsto (fun x : ℝ =>
        (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod Q) = (r : ZMod Q)),
             ArithmeticFunction.vonMangoldt n)/x)
          Filter.atTop (nhds (1/(Q.totient : ℝ))) := by
    have sets (k : ℕ) : Finset.Icc 0 k = Finset.range (k+1) := by ext n; simp [Nat.lt_succ_iff]
    simpa [sets, Finset.sum_filter, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, one_div, eq_comm] using
      ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop r.isUnit
  obtain ⟨N, _, hn, hfour, hbad⟩ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledFixedResidualObstruction rh (ap 446185740) 0
  have hev : Even N := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hfour)
  obtain ⟨e,he,hu,hl⟩ := claim rh N hn hev
  exact (not_lt_of_ge hl) (hbad e he hu)
