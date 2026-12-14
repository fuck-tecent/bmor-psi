import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Layers

noncomputable section

open Set Filter MeasureTheory Finset
open scoped Topology

namespace AquilaSpline

def cumulative (a x : ℝ) := 1 + ∑' k, a^(k+1) * accum k x

theorem cumulative_finite (a x : ℝ) (N : ℕ) (hx : x ≤ N) :
    cumulative a x = 1 + ∑ k ∈ range N, a^(k+1)*accum k x := by
  rw [cumulative, tsum_eq_sum]
  intro k hk
  have h : N ≤ k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
  have h' : x < (k+1 : ℕ) := hx.trans_lt (Nat.cast_lt.mpr (by omega))
  rw [accum_vanish _ h', mul_zero]

theorem cumulative_continuous (a : ℝ) : Continuous (cumulative a) := by
  refine continuous_iff_continuousAt.mpr (fun x ↦ ?_)
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have hc : Continuous (fun y ↦ 1 + ∑ k ∈ range N, a^(k+1)*accum k y) :=
    (continuous_const (y := (1:ℝ))).add (continuous_finsetSum (range N)
      (fun k _ ↦ (continuous_const (y := a^(k+1))).mul (accum_continuous k)))
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hN] with y hy
  exact cumulative_finite _ _ _ hy.le

theorem accum_vanish_le_one (k : ℕ) {x : ℝ} (hx : x ≤ 1) : accum k x = 0 := by
  rcases le_or_gt x 0 with h | h
  · exact accum_vanish _ (h.trans_lt (by positivity))
  · rw [accum, intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ _ : ℝ in Ioo 0 x, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ layer_vanish _ (lt_of_lt_of_le (ht.2.trans_le hx) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))
      _ = 0 := by simp

theorem cumulative_initial (a : ℝ) {x : ℝ} (hx : x ≤ 1) : cumulative a x = 1 := by
  simp [cumulative, accum_vanish_le_one _ hx]

theorem cumulative_ge_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 1 ≤ cumulative a x := by
  have h : ∀ k : ℕ, 0 ≤ a^(k+1)*accum k x := fun k ↦ mul_nonneg (pow_nonneg ha _) (accum_nonneg _ _)
  exact le_add_of_nonneg_right (tsum_nonneg h)

theorem weighted_layer_sum (N : ℕ) (a x : ℝ) (hx : 1 ≤ x) :
    (∑ k ∈ range (N+1), a^(k+1)*layer k x) =
      a/x * (1 + ∑ k ∈ range N, a^(k+1)*accum k (x-1)) := by
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  simp only [layer, ite_eq_left hx, Nat.zero_add, pow_one, mul_one, accum]
  have he (k : ℕ) :
      a^(k+1+1)*((∫ t in (0:ℝ)..x-1, layer k t)/x) =
        a/x*(a^(k+1)*(∫ t in (0:ℝ)..x-1, layer k t)) := by rw [pow_succ]; ring
  simp only [he]
  ring

theorem cumulative_deriv (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (cumulative a) (a * cumulative a (x-1)/x) x := by
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have hsum := HasDerivAt.fun_sum (u := range (N+1))
    (fun k _ ↦ (accum_hasDerivAt k hx).const_mul (a^(k+1)))
  have hd := hsum.const_add (1 : ℝ)
  have he := weighted_layer_sum N a x hx.le
  rw [← cumulative_finite a (x-1) N (by linarith)] at he
  rw [he] at hd
  have ha : a/x*cumulative a (x-1) = a*cumulative a (x-1)/x := by ring
  rw [ha] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hN] with y hy
  exact cumulative_finite _ _ _ (hy.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))

theorem cumulative_monotone {a : ℝ} (ha : 0 ≤ a) : Monotone (cumulative a) := by
  have h : MonotoneOn (cumulative a) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (cumulative_continuous _).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (cumulative_deriv a hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(cumulative_deriv a hx).deriv]
      exact div_nonneg (mul_nonneg ha (zero_le_one.trans (cumulative_ge_one ha _))) (zero_le_one.trans hx.le)
  intro x y hxy
  by_cases hx : 1 ≤ x
  · exact h hx (hx.trans hxy) hxy
  · rw [cumulative_initial a (le_of_not_ge hx)]
    exact cumulative_ge_one ha y

end AquilaSpline
