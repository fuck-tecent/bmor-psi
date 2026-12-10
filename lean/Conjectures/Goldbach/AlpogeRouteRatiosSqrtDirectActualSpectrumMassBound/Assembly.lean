import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectActualSpectrumMassBound.Small
open MeasureTheory Set Finset Complex ArithmeticFunction
open scoped Classical
namespace DirectActualMass
/- Uses SqrtPrincipalEndpoint (383fe5c8), SqrtFinitePrimitiveConductorActualBudget
(f7911f00), and SqrtPrimitiveMellinInversion, from the public Goldbach proof tree. -/
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
theorem assemble (principal : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (count N) ∧
      |(∑' p : ℕ × ℕ, count N p) -
        (Real.pi/8)*(N : ℝ)^2*(∫ u in Set.Ioi (0 : ℝ), u^2*w u)| /
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/8)) (finiteSmall : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let η : ℝ := 1/32
      let mass := fun (q : ℕ) [NeZero q] =>
        ∫ p : ℝ × ℝ, ‖W (point η p.1) (point η p.2)*S q (point η p.1) (point η p.2)‖
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
      (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ 1/80)) : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*(deriv χ.LFunction s/χ.LFunction s)*
          (deriv (star χ).LFunction t/(star χ).LFunction t)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    let term := fun (N : ℕ) (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ,
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q s t
    let L := fun (N : ℕ) (η : ℝ) =>
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then 0 else @term N η q ⟨hq⟩).re/
          ((N : ℝ)*(N.totient : ℝ)*(2*Real.pi)^2)
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
        Pmain N+L N η-(1/8+1/32+1/80) ≤ mass N) := by
  classical
  intro gr s w W l S P M term L hg η he he₁ N hN _
  have hn : 2≤N := by omega
  have hN0 : 0<N := by omega
  have hr : (0:ℝ)<N := by exact_mod_cast hN0
  have ht : (0:ℝ)<N.totient := by exact_mod_cast Nat.totient_pos.mpr hN0
  let den : ℝ := (N:ℝ)*N.totient
  have hd : 0<den := mul_pos hr ht
  let main : ℝ := Real.pi/8*(N:ℝ)^2*(∫ u in Ioi (0:ℝ), u^2*sel u)
  have hp : Summable (wt N) ∧ |(∑' p,wt N p)-main|/den ≤ 1/8 := principal N hN
  have hx : Summable (excess N) ∧ (∑' p,excess N p)/(N:ℝ) ≤ 1/32 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic N hN
  have hf : (N:ℝ)^(2*a)/((N.totient:ℝ)*piSq) * (∑ q ∈ sm N,normTerm q) ≤ 1/80 := by
    dsimp only [normTerm,pairs,sm,a,kernel,line,sel,sinc,piSq]
    simp only [MulChar.star_eq_inv]
    exact finiteSmall N hN
  have hsmall := small_budget hg hn hf
  have hall := total_le hg hn hp.1 hx.1
  rw [← split_values hN0] at hall
  let bigVal := ∑ q ∈ big N,value N q
  let smVal := ∑ q ∈ sm N,value N q
  have hL : L N η = bigVal/den := by
    change (∑ q ∈ big N, actual N η q).re/(den*piSq) = _
    rw [Complex.re_sum]
    have eqsum : (∑ q ∈ big N, (actual N η q).re) = bigVal*piSq := by
      rw [show bigVal*piSq = ∑ q ∈ big N, value N q*piSq from Finset.sum_mul _ _ _]
      apply sum_congr rfl
      exact fun q hq => actual_re hg hn (by have := (mem_filter.mp hq).2; omega) he he₁
    rw [eqsum]
    field_simp [piSq_pos.ne']
  have hP : P N = main/den := by
    change (Real.pi/8)*(N:ℝ)/(N.totient:ℝ)*(∫ u in Ioi (0:ℝ), u^2*sel u) = _
    dsimp only [main,den]
    field_simp
  have hmain : main/den-(∑' p,wt N p)/den ≤ 1/8 := by
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right (by rw [← neg_sub]; exact neg_le_abs _ ) hd.le).trans hp.2
  have hm : (∑' p,diag N p)/(N:ℝ) = M N := by
    rw [(diag_sum N).2]
    simp_rw [amp_normalize hN0]
    rw [← Finset.sum_div]
    dsimp only [M]
    ring
  have hnorm := div_le_div_of_nonneg_right hall hd.le
  change (bigVal+smVal+(∑' p,wt N p))/den ≤
    (N.totient:ℝ)*((∑' p,diag N p)+(∑' p,excess N p))/den at hnorm
  have heq (v : ℝ) : (N.totient:ℝ)*v/den=v/(N:ℝ) := by dsimp only [den]; field_simp
  rw [heq,add_div (∑' p,diag N p),hm,add_div,add_div] at hnorm
  change -smVal/den ≤ _ at hsmall
  rw [neg_div] at hsmall
  rw [hL,hP]
  linarith only [hnorm,hsmall,hmain,hx.2]
end DirectActualMass
