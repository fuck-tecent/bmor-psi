import Conjectures.Erdos.SmoothTriplesClosedThresholdPrefixDiscrepancy

namespace ST
open Filter
open scoped Classical

theorem discrepancy (S : ℝ → ℕ → Prop) (x : ℝ → ℕ → ℤ)
    (hs : ∀ X n, S X n ↔ ∀ p : ℕ, p.Prime → p ∣ n → ((p^2:ℕ):ℝ) ≤ X)
    (hx : ∀ X n, x X n = if 0 < n ∧ S X n then 1 else 0) (a : ℕ) (ha : 0 < a) :
    Tendsto (fun X : ℝ => ((∑ n ∈ Finset.Icc 1 ⌊X/(a:ℝ)⌋₊,
      |x X n - x (X/(a:ℝ)) n| : ℤ):ℝ) / X) atTop (nhds 0) := by
  have up : Tendsto (fun X : ℝ => (Real.log 4 + 1) / Real.log (Real.sqrt X))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_sqrt_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))] with X hX h
  let Y := X / (a:ℝ)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hyx : Y ≤ X := div_le_self hX.le (by exact_mod_cast ha)
  have hd : ((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => x X n ≠ x Y n)).card ≤
      ⌊Real.sqrt Y⌋₊ * Nat.primeCounting ⌊Real.sqrt X⌋₊ := by
    simp only [hx, hs]
    exact Conjectures.Erdos.SmoothTriplesClosedThresholdPrefixDiscrepancy X Y hy hyx
  have eq : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, |x X n - x Y n| : ℤ) =
      (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => x X n ≠ x Y n)).card : ℤ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro n _
    rw [hx, hx]
    split_ifs <;> norm_num <;> grind
  rw [eq, Int.cast_natCast]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) hX.le) ?_
  rw [Nat.cast_mul]
  have sq := (Nat.floor_le (Real.sqrt_nonneg Y)).trans (Real.sqrt_le_sqrt hyx)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul sq h (Nat.cast_nonneg _) (Real.sqrt_nonneg X)) hX.le) (le_of_eq ?_)
  rw [← mul_div_assoc, div_right_comm, mul_left_comm, Real.mul_self_sqrt hX.le,
    mul_div_cancel_right₀ _ hX.ne']

end ST
