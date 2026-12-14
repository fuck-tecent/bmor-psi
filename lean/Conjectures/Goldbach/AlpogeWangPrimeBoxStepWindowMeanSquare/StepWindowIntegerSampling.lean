import Mathlib

open MeasureTheory
open scoped Interval BigOperators
noncomputable section
namespace StepWindowIntegerSampling

set_option maxHeartbeats 1000000 in
theorem compare (a D : ℝ) (N : ℕ) (f : ℕ → ℂ) (g : ℝ → ℂ)
    (hD : 0 ≤ D) (hg : IntegrableOn (fun x => ‖g x‖^2) (Set.Icc a (a+(N : ℝ))))
    (hlocal : ∀ i < N, ∀ x ∈ Set.Ico (a+(i : ℝ)) (a+(i : ℝ)+1), ‖f i-g x‖ ≤ D) :
    (∑ i ∈ Finset.range N, ‖f i‖^2) ≤
      2*(∫ x in a..a+(N : ℝ), ‖g x‖^2) + 2*(N : ℝ)*D^2 := by
  let b := fun i : ℕ => a+(i : ℝ)
  let Q := fun x => ‖g x‖^2
  have bw (i : ℕ) : b (i+1) = b i+1 := by simp [b, add_assoc]
  have ble (i : ℕ) : b i ≤ b (i+1) := by rw [bw]; linarith
  have int (i : ℕ) (hi : i < N) : IntervalIntegrable Q volume (b i) (b (i+1)) := by
    have hbot : a ≤ b i := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have hi' : ((i+1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have htop : b (i+1) ≤ a+(N : ℝ) := add_le_add_right hi' a
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (ble i)).mpr
      (hg.mono_set (Set.Icc_subset_Icc hbot htop))
  have one (i : ℕ) (hi : i < N) :
      ‖f i‖^2 ≤ 2*(∫ x in b i..b (i+1), Q x) + 2*D^2 := by
    have bound (x : ℝ) (hx : x ∈ Set.Ico (b i) (b (i+1))) :
        ‖f i‖^2 ≤ 2*Q x+2*D^2 := by
      have hbdd : ‖f i-g x‖ ≤ D := hlocal i hi x (by simpa only [bw] using hx)
      have ht : ‖f i‖ ≤ ‖g x‖+D := by
        calc
          _ = ‖g x+(f i-g x)‖ := by congr 1; abel
          _ ≤ ‖g x‖+‖f i-g x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right hbdd _
      exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by dsimp [Q]; nlinarith [sq_nonneg (‖g x‖-D)])
    have hk : IntervalIntegrable (fun x => 2*Q x+2*D^2) volume (b i) (b (i+1)) :=
      ((int i hi).const_mul 2).add intervalIntegrable_const
    have hl : IntervalIntegrable (fun _ : ℝ => ‖f i‖^2) volume (b i) (b (i+1)) :=
      intervalIntegrable_const
    have normle : (∫ x in b i..b (i+1), ‖f i‖^2) ≤
        ∫ x in b i..b (i+1), (2*Q x+2*D^2) := by
      rw [intervalIntegral.integral_of_le (ble i), intervalIntegral.integral_of_le (ble i),
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (ble i)).1 hl)
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (ble i)).1 hk)
        measurableSet_Ico bound
    rw [intervalIntegral.integral_add ((int i hi).const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at normle
    simpa only [intervalIntegral.integral_const, bw, add_sub_cancel_left, smul_eq_mul, one_mul] using normle
  calc
    _ ≤ ∑ i ∈ Finset.range N, (2*(∫ x in b i..b (i+1), Q x) + 2*D^2) :=
      Finset.sum_le_sum fun i hi => one i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        intervalIntegral.sum_integral_adjacent_intervals int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [b, Q, Nat.cast_zero, add_zero]
      ring

end StepWindowIntegerSampling
end
