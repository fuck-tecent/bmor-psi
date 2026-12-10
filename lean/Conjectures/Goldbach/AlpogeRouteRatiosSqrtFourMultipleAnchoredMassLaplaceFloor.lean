import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleAnchoredMassLaplaceFloor.Convolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleAnchoredMassLaplaceFloor.Weights
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourClassAnchoredPrimeLaplaceLimit

open Filter Finset FourMass
open scoped Topology

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleAnchoredMassLaplaceFloor : (by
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
    let ap4 := ∀ r : (ZMod 4)ˣ,
      Filter.Tendsto (fun x : ℝ =>
        (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod 4) = (r : ZMod 4)),
           ArithmeticFunction.vonMangoldt n)/x)
        Filter.atTop (nhds (1/2 : ℝ))
    let W := fun (x : ℝ) (k : ℕ) =>
      ((4*(k+1) : ℕ) : ℝ)^2*Real.exp (-((4*(k+1) : ℕ) : ℝ)/x)
    ap4 →
    (∀ x : ℝ, 0 < x → Summable (fun k : ℕ => W x k*mass (4*(k+1)) (1/32))) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      3/8 ≤ (∑' k : ℕ, W x k*mass (4*(k+1)) (1/32))/x^3)) := by
  classical
  intro w Λ main count anchor coprimeCount prim P0 coeff0 F spectrum remaining mass ap4 W hAP
  have sameAnchor (n : ℕ) : anchor (1/32) n = FourMass.anchor n := by
    dsimp only [anchor, FourMass.anchor]; norm_num
  have hmass (x : ℝ) (k : ℕ) : W x k * mass (4*(k+1)) (1/32) =
      restricted (coeff x) (idx k) := by
    let N := idx k
    have hN : 0 < (N:ℝ) := by dsimp [N,idx]; positivity
    change ((N:ℝ)^2 * Real.exp (-(N:ℝ)/x)) * _ = _
    dsimp only [mass, restricted]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    change _ * (if N.Coprime n then _ else _) = (if N.Coprime n then _ else _)
    by_cases hc : N.Coprime n
    · rw [if_pos hc, if_pos hc, sameAnchor, sameAnchor]
      have hnm : n + (N-n) = N := by change n ∈ range (N+1) at hn; have := mem_range.mp hn; omega
      have hreal : (n:ℝ)+((N-n:ℕ):ℝ) = N := by exact_mod_cast hnm
      have he : Real.exp (-(N:ℝ)/x) = Real.exp (-(n:ℝ)/x)*Real.exp (-((N-n:ℕ):ℝ)/x) := by
        rw [← Real.exp_add]; congr 1; rw [← hreal]; ring
      rw [he, Real.sqrt_mul (Nat.cast_nonneg _)]
      dsimp only [Λ, FourMass.coeff]
      field_simp
      dsimp only [N, idx]
      ring
    · simp [hc]
  have cmp (x : ℝ) (hx : 0 < x) := FourMass.compare (coeff_nonneg x) (coeff_summable hx)
  have hp (r : (ZMod 4)ˣ) : Tendsto (fun x : ℝ => (∑' n, pick (r : ZMod 4) (coeff x) n)/x^(3/2:ℝ)) atTop (𝓝 (Real.sqrt Real.pi/4)) := by
    have h := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourClassAnchoredPrimeLaplaceLimit hAP r).2
    apply h.congr
    intro x
    congr 1
    apply tsum_congr
    intro n
    unfold pick
    split_ifs with hn
    · simp [hn, FourMass.coeff, FourMass.anchor, hn.1.ne_zero, ArithmeticFunction.vonMangoldt_apply_prime hn.1]
    · simp only [if_neg hn]
  have lim := (hp (1 : (ZMod 4)ˣ)).mul (hp (-1 : (ZMod 4)ˣ))
  have lim' := lim.const_mul 2
  have floor : (3/8 : ℝ) < 2*(Real.sqrt Real.pi/4*(Real.sqrt Real.pi/4)) := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three]
  refine ⟨fun x hx => by simpa only [hmass] using (cmp x hx).1, ?_⟩
  filter_upwards [lim'.eventually (lt_mem_nhds floor), eventually_gt_atTop (0:ℝ)] with x h hx
  simp only [Units.val_one, Units.val_neg, Pi.mul_apply] at h
  simp only [hmass]
  have hpow : x^(3/2:ℝ)*x^(3/2:ℝ) = x^3 := by
    rw [← Real.rpow_add hx, show (3/2:ℝ)+3/2=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply le_trans (b := 2*((∑' n, pick 1 (coeff x) n)*(∑' n, pick (-1) (coeff x) n))/x^3)
  · convert h.le using 1 <;> rw [← hpow] <;> ring
  · exact div_le_div_of_nonneg_right (cmp x hx).2 (by positivity)
