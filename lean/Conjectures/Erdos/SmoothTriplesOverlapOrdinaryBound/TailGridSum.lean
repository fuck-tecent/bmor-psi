import Mathlib

namespace OrdinaryTailInput

private theorem inner (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (j:ℝ)) = k * ((k:ℝ)+1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

private theorem outer (m : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (i:ℝ) * ((m-i)*(m-i+1)/2)) =
      m*(m+1)*k*(k+1)/4 - (2*m+1)*k*(k+1)*(2*k+1)/12 + (k:ℝ)^2*(k+1)^2/8 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

theorem grid_sum (n : ℕ) (hn : 4 ≤ n) :
    (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i), (i:ℝ)*(j:ℝ)) =
      (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)/24 := by
  refine Eq.trans ?_ ((outer ((n:ℝ)-2) (n-2)).trans ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, inner, Nat.cast_sub (Finset.mem_Icc.mp hi).2,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  · rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    ring

open Filter Topology

theorem grid_limit :
    Tendsto (fun n : ℕ => 2*((3/28:ℝ)/n)^4 *
      ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)/24)) atTop (𝓝 (27/2458624)) := by
  have lim (x : ℝ) : Tendsto (fun n : ℕ => 1 - x / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := x)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := (((lim 1).mul (lim 2)).mul (lim 3)).const_mul (27/2458624)
  simp only [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end OrdinaryTailInput
