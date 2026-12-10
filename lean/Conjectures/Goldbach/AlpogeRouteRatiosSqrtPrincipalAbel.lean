import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel.Effective
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative

open SqrtAbelWeighted

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel : (by
  classical
  exact
    let ψError := fun K : ℝ =>
      ∀ x : ℝ, 0 ≤ x →
        |Chebyshev.psi x-x| ≤ K*Real.sqrt x*(1+Real.log (1+x))^2
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    let count := fun (N : ℝ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    ∀ (K N : ℝ), 0 ≤ K → 1 ≤ N → ψError K →
      Summable (count N) ∧
      |(∑' p : ℕ × ℕ, count N p) -
        (Real.pi/8)*N^2*(∫ u in Set.Ioi (0 : ℝ), u^2*w u)| ≤
        256000*K*N^(3/2 : ℝ)*(1+Real.log N)^2 +
          1160000*K^2*N*(1+Real.log N)^4) := by
  classical
  dsimp only
  intro K N hK hN hψ
  let L := K*(1+Real.log N)^2
  have hL : 0 ≤ L := mul_nonneg hK (sq_nonneg _)
  have hNp : 0 < N := by linarith
  have hG (u : ℝ) (hu : 0 < u) :
      |G (N*u)-Real.pi/24*(N*u)^3| ≤
        ((4/5)*L*N^(5/2:ℝ))*((1+u)^2*u^(5/2:ℝ)) +
        ((9/8)*L^2*N^2)*((1+u)^4*u^2) := by
    have hNu : 0 ≤ N*u := by positivity
    have hc := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative K hK hψ (N*u) hNu
    let κ := K*(1+Real.log (1+N*u))^2
    change |(∑ i ∈ Finset.range (⌊N*u⌋₊+1), ∑ j ∈ Finset.range (⌊N*u⌋₊+1-i), wt i*wt j)
      -Real.pi/24*(N*u)^3| ≤ (4/5)*κ*(N*u)^(5/2:ℝ)+(9/8)*κ^2*(N*u)^2 at hc
    rw [← G_triangular hNu] at hc
    have hk : κ ≤ L*(1+u)^2 := by
      have hz : 0 ≤ 1+Real.log (1+N*u) := by linarith [Real.log_nonneg (show 1 ≤ 1+N*u by linarith)]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz (SqrtAbelJoin.log_scale hN hu) 2) hK
      simpa only [κ,L,mul_pow,mul_assoc] using h
    have hk₀ : 0 ≤ κ := mul_nonneg hK (sq_nonneg _)
    calc
      _ ≤ _ := hc
      _ ≤ (4/5)*(L*(1+u)^2)*(N*u)^(5/2:ℝ)+(9/8)*(L*(1+u)^2)^2*(N*u)^2 := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀ hk 2) (by norm_num)) (by positivity))
      _ = _ := by rw [Real.mul_rpow hNp.le hu.le]; ring
  obtain ⟨hs,he⟩ := SqrtAbelEffective.estimate N L hNp hL hG
  refine ⟨hs,he.trans_eq ?_⟩
  dsimp [L]; ring

