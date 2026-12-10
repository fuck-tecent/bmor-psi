import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Weighted
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Budget

open MeasureTheory Set SqrtCumulative
namespace SqrtPrincipalEndpoint

private theorem rect {t : ℝ} (ht : 0 ≤ t) :
    Weighted.G t = ∑ m ∈ Finset.range (⌊t⌋₊+1), ∑ n ∈ Finset.range (⌊t⌋₊+1-m), w m*w n := by
  classical
  unfold Weighted.G
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_filter]
  change ∑ n ∈ (Finset.range (⌊t⌋₊+1)).filter (fun n : ℕ => (m:ℝ)+(n:ℝ) ≤ t), w m*w n = _
  congr 1
  ext n
  have hm' := Finset.mem_range.mp hm
  simp only [Finset.mem_filter,Finset.mem_range]
  rw [← Nat.cast_add,← Nat.le_floor_iff ht]
  omega

theorem cumulative {κ t : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (hψ : ∀ y ∈ Set.Icc 0 t, |Chebyshev.psi y-y| ≤ κ*Real.sqrt y) :
    |Weighted.G t - (Real.pi/24)*t^3| ≤ (4/5)*κ*t^(5/2 : ℝ)+(9/8)*κ^2*t^2 := by
  classical
  have he : ∀ x ∈ Set.Icc 0 t, |H x-M x| ≤ (3/2)*κ*x := by
    intro x hx
    exact Herror hx.1 (fun y hy => hψ y ⟨hy.1,hy.2.trans hx.2⟩)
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
  rw [rect ht]
  change |(∑ i ∈ A, ∑ j ∈ Finset.range (⌊t⌋₊+1-i), w i*w j) - (Real.pi/24)*t^3| ≤
    (4/5)*κ*t^(5/2:ℝ)+(9/8)*κ^2*t^2
  rw [hS]
  have houter : |T-Real.pi/24*t^3| ≤ (2/5)*κ*t^(5/2:ℝ) := outer ht he
  exact (abs_sub_le _ T _).trans ((add_le_add hinner houter).trans_eq (by ring))
theorem scaled {N u : ℝ} (hN : 1 ≤ N) (hu : 0 < u)
    (hψ : ∀ y : ℝ, 0 ≤ y → |Chebyshev.psi y-y| ≤
      (9+Real.log (1+y)^2/(8*Real.pi))*Real.sqrt y) :
    |Weighted.G (N*u) - (Real.pi/24)*(N*u)^3| ≤
      ((4/5)*K N*N^(5/2:ℝ))*((1+u)^2*u^(5/2:ℝ)) +
      ((9/8)*(K N)^2*N^2)*((1+u)^4*u^2) := by
  have hNp : 0 < N := by linarith
  have hk : 0 ≤ K N := by unfold K; positivity
  have hd : 0 < 8*Real.pi := by positivity
  have hG := cumulative (t:=N*u) (κ:=K N*(1+u)^2) (by positivity) (by positivity) (by
    intro y hy
    refine (hψ y hy.1).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hpos : 0 < 1+y := by linarith [hy.1]
    have hm : 1+y ≤ N*(1+u) := by linarith [hy.2]
    have hl := Real.log_le_log hpos hm
    rw [Real.log_mul hNp.ne' (by positivity : 1+u ≠ 0)] at hl
    have hl' : Real.log (1+y) ≤ (1+Real.log N)*(1+u) := by
      nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+u),
        mul_nonneg (Real.log_nonneg hN) hu.le]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith [hy.1] : 1 ≤ 1+y)) hl' 2
    rw [mul_pow] at hs
    unfold K
    have hs' := div_le_div_of_nonneg_right hs hd.le
    have h1 : 1 ≤ (1+u)^2 := by nlinarith [sq_nonneg u]
    calc
      _ ≤ 9*(1+u)^2 + ((1+Real.log N)^2*(1+u)^2)/(8*Real.pi) :=
        by linarith only [h1, hs']
      _ = _ := by ring)
  apply hG.trans_eq
  rw [Real.mul_rpow hNp.le hu.le]
  ring
end SqrtPrincipalEndpoint
