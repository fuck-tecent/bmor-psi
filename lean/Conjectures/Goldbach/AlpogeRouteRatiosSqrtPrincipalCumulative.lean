import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative.Bounds

open MeasureTheory SqrtCumulative

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative : (by
  classical
  exact
    let ψError := fun K : ℝ =>
      ∀ x : ℝ, 0 ≤ x →
        |Chebyshev.psi x-x| ≤ K*Real.sqrt x*(1+Real.log (1+x))^2
    let S := fun t : ℝ =>
      ∑ m ∈ Finset.range (⌊t⌋₊+1), ∑ n ∈ Finset.range (⌊t⌋₊+1-m),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
          (Real.sqrt (n : ℝ)*ArithmeticFunction.vonMangoldt n)
    ∀ K : ℝ, 0 ≤ K → ψError K → ∀ t : ℝ, 0 ≤ t →
      let κ := K*(1+Real.log (1+t))^2
      |S t - (Real.pi/24)*t^3| ≤
        (4/5)*κ*t^(5/2 : ℝ)+(9/8)*κ^2*t^2) := by
  classical
  dsimp only
  intro K hK hψ t ht
  let κ := K*(1+Real.log (1+t))^2
  have hκ : 0 ≤ κ := mul_nonneg hK (sq_nonneg _)
  have he : ∀ x ∈ Set.Icc 0 t, |H x-M x| ≤ (3/2)*κ*x := by
    intro x hx
    refine Herror hx.1 (fun y hy => (hψ y hy.1).trans ?_)
    have hl := Real.log_le_log (by linarith [hy.1] : 0 < 1+y) (by linarith [hy.2,hx.2] : 1+y ≤ 1+t)
    have hn := Real.log_nonneg (by linarith [hy.1] : 1 ≤ 1+y)
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (1+y))
      (by linarith only [hl] : 1+Real.log (1+y) ≤ 1+Real.log (1+t)) 2
    dsimp only [κ]
    calc
      _ ≤ K*Real.sqrt y*(1+Real.log (1+t))^2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  let A := Finset.range (⌊t⌋₊+1)
  let T := ∑ i ∈ A, w i*M (t-i)
  have hS :
      (∑ i ∈ A, ∑ j ∈ Finset.range (⌊t⌋₊+1-i), w i*w j) = ∑ i ∈ A, w i*H (t-i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    change i ∈ Finset.range (⌊t⌋₊+1) at hi
    have hle : i ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [H,pref,Nat.floor_sub_natCast,Finset.mul_sum,show ⌊t⌋₊-i+1=⌊t⌋₊+1-i by omega]
  have hlayer := layerH (fun _ => 1) continuous_const ht
  simp only [one_mul,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hlayer
  have hinner : |(∑ i ∈ A, w i*H (t-i))-T| ≤
      ((3/2)*κ)*((4/15)*t^(5/2:ℝ) + (3/4)*κ*t^2) := by
    calc
      _ = |∑ i ∈ A, w i*(H (t-i)-M (t-i))| := by
        simp only [T,mul_sub,Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ A, |w i*(H (t-i)-M (t-i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ A, ((3/2)*κ)*(w i*(t-i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := (mem_bound ht i).mp hi
        rw [abs_mul,abs_of_nonneg (wpos i)]
        exact (mul_le_mul_of_nonneg_left
          (he (t-i) ⟨sub_nonneg.mpr hi', sub_le_self _ (Nat.cast_nonneg _)⟩) (wpos i)).trans_eq (by ring)
      _ = ((3/2)*κ)*(∫ x in 0..t, H x) := by rw [hlayer,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (H_integral_upper ht he) (by positivity)
  change |(∑ i ∈ A, ∑ j ∈ Finset.range (⌊t⌋₊+1-i), w i*w j) - (Real.pi/24)*t^3| ≤
    (4/5)*κ*t^(5/2:ℝ)+(9/8)*κ^2*t^2
  rw [hS]
  have houter : |T-Real.pi/24*t^3| ≤ (2/5)*κ*t^(5/2:ℝ) := outer ht he
  exact (abs_sub_le _ T _).trans ((add_le_add hinner houter).trans_eq (by ring))

