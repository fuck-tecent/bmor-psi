import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTailSum

/- BrickAuxStarTailGrid -/
section

/-! Adapted from our WeakChenLi2026S2SieveLower.TailGrid and Tail
(Goldbach-Proofs, Apache-2.0). Bound the mass in each half-open cell by
a closed interval estimate. The final endpoint exceeds 0.5949 / 9. -/
open Finset Wang2.Tail
open scoped Classical
noncomputable section
namespace EXBrick.Star

variable {P : Finset ℕ} {x w : ℕ → ℝ}

private theorem step_mono : Monotone edge :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) (by norm_num)

private theorem edge_base (i : ℕ) : 0.03794 ≤ edge i := by
  simpa [edge] using step_mono (Nat.zero_le i)

private theorem log_step : 1/101 ≤ Real.log (1.01:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1.01:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem log_cap : Real.log (0.19829 / 0.03794) + 1/10^10 ≤ 1.654 := by
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.654 - 1/10^10) 12)
  norm_num [sum_range_succ, Nat.factorial]

private theorem edge_log (i : ℕ) :
    Real.log (0.19829 / edge i) + 1/10^10 ≤ 1.654 - i/101 := by
  have hp : 0 < edge i := lt_of_lt_of_le (by norm_num) (edge_base i)
  have hr := log_cap
  rw [Real.log_div (by norm_num) hp.ne', edge, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  rw [Real.log_div (by norm_num) (by norm_num)] at hr
  linarith [mul_le_mul_of_nonneg_left log_step (Nat.cast_nonneg (α := ℝ) i)]

private theorem one_cell (hm : Measure P x w 0.19829)
    {i : ℕ} (hi : i < 56) {S : Finset ℕ} (hs : S ⊆ firsts P x)
    (hx : ∀ p ∈ S, edge i ≤ x p ∧ x p ≤ edge (i+1)) :
    (∑ p ∈ S, price P x w p) ≤ cell i := by
  have he := edge_base i
  have he' := edge_base (i+1)
  have hu : edge (i+1) ≤ 0.1 :=
    (step_mono (show i+1 ≤ 56 by omega)).trans (by norm_num [edge])
  let m : ℝ := 1.654 - i/101
  have hm' : m ≤ 1.66 := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hm0 : 0 ≤ m := by
    have hi' : (i:ℝ) < 56 := by exact_mod_cast hi
    unfold m
    linarith
  have hsum : (∑ p ∈ S, w p) ≤ 0.01001 := by
    refine le_trans ?_ ((hm.weights _ _ (by linarith : 0.01 ≤ edge i)
      (step_mono (Nat.le_succ i)) (by linarith)).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => hm.nn _ (mem_filter.mp hp).1)
      exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp (hs hp)).1, hx p hp⟩
    · have heq : edge (i+1) / edge i = 1.01 := by
        unfold edge
        rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
      rw [heq]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (1.01:ℝ) by norm_num)]
  calc
    _ ≤ ∑ p ∈ S, w p * major (edge (i+1)) m := by
      refine sum_le_sum fun p hp => ?_
      exact price_le hm (by norm_num) (hs hp) he (hx p hp).1 (hx p hp).2 hu (edge_log i) hm'
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (major_nonneg he' hu hm0)

theorem grid_sum (hm : Measure P x w 0.19829)
    {Fs : Finset (Finset ℕ)} {F : Finset ℕ → ℝ}
    (h : ∀ s ∈ Fs, 7 ≤ s.card ∧ Bad P x w F s) :
    (∑ s ∈ Fs, F s) ≤ ∑ i ∈ range 56, cell i := by
  let T (i : ℕ) := (firsts P x).filter fun p => x p < edge i
  have hl : 0.0661 < edge 56 := by norm_num [edge]
  have hsub : T 56 = firsts P x :=
    filter_eq_self.mpr fun _ hp => lt_of_le_of_lt (mem_filter.mp hp).2.2 hl
  refine (select_sum hm h).trans ?_
  rw [← hsub]
  suffices h : ∀ n ≤ 56, (∑ p ∈ T n, price P x w p) ≤ ∑ i ∈ range n, cell i from
    h 56 le_rfl
  intro n hn
  induction n with
  | zero =>
    have h0 : T 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hp',hpe⟩ := mem_filter.mp hp
      exact not_lt.mpr (mem_filter.mp hp').2.1 (by simpa [edge] using hpe)
    simp [h0]
  | succ n ih =>
    have he := step_mono (Nat.le_succ n)
    have hs : (T (n+1)).filter (fun p => x p < edge n) = T n := by
      ext p
      simp only [T, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans_le he⟩, h.2⟩⟩
    rw [← sum_filter_add_sum_filter_not _ (fun p => x p < edge n), hs, sum_range_succ]
    refine add_le_add (ih (by omega)) (one_cell hm hn ?_ ?_)
    · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
    · intro p hp
      obtain ⟨hp',hn'⟩ := mem_filter.mp hp
      exact ⟨le_of_not_gt hn',(mem_filter.mp hp').2.le⟩

end EXBrick.Star
end

end
