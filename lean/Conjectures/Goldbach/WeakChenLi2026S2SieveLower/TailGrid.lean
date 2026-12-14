import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailSum

/-! A geometric progression of intervals for the least prime. The
polynomial envelope in each cell will be checked with integer arithmetic. -/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail

variable {P : Finset ℕ} {x w : ℕ → ℝ} {Z θ τ R : ℝ}

def edge (τ : ℝ) (i : ℕ) := τ * (1.01 : ℝ)^i

theorem edge_mono (hτ : 0 ≤ τ) : Monotone (edge τ) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hτ

theorem edge_base (hτ : 0 ≤ τ) (i : ℕ) : τ ≤ edge τ i := by
  simpa [edge] using edge_mono hτ (Nat.zero_le i)

def cell (τ R : ℝ) (i : ℕ) := 0.01001 * major τ (edge τ (i+1)) (R - i/101)

private theorem log_step : 1/101 ≤ Real.log (1.01:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1.01:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem edge_log (hZ : 0 < Z) (hτ : 0 < τ)
    (hR : Real.log (Z/τ) + 1/10^10 ≤ R) (i : ℕ) :
    Real.log (Z / edge τ i) + 1/10^10 ≤ R - i/101 := by
  have hp := hτ.trans_le (edge_base hτ.le i)
  rw [Real.log_div hZ.ne' hp.ne', edge, Real.log_mul hτ.ne' (by positivity), Real.log_pow]
  rw [Real.log_div hZ.ne' hτ.ne'] at hR
  linarith [mul_le_mul_of_nonneg_left log_step (Nat.cast_nonneg (α := ℝ) i)]

private theorem one_cell (hm : Measure P x w Z) (hZ : 0 < Z) (hZ' : Z ≤ 1)
    (hθ : 0.579 ≤ θ) (hθ' : θ ≤ 1) (hτ : 0.01 ≤ τ)
    (hR : Real.log (Z/τ) + 1/10^10 ≤ R) (hR' : R ≤ 2.25)
    {i : ℕ} (hi : edge τ (i+1) ≤ 0.1)
    {S : Finset ℕ} (hs : S ⊆ firsts P x τ)
    (hx : ∀ p ∈ S, edge τ i ≤ x p ∧ x p ≤ edge τ (i+1)) :
    (∑ p ∈ S, price P x w θ τ p) ≤ cell τ R i := by
  have ht : 0 < τ := by linarith
  have he := edge_base ht.le i
  have he' := edge_base ht.le (i+1)
  let m := R - i/101
  have hm' : m ≤ 2.25 := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsum : (∑ p ∈ S, w p) ≤ 0.01001 := by
    refine le_trans ?_ ((hm.weights _ _ (hτ.trans he)
      (edge_mono ht.le (Nat.le_succ i)) (by linarith)).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => hm.nn _ (mem_filter.mp hp).1)
      exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp (hs hp)).1, hx p hp⟩
    · have heq : edge τ (i+1) / edge τ i = 1.01 := by
        unfold edge
        rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
      rw [heq]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (1.01:ℝ) by norm_num)]
  calc
    _ ≤ ∑ p ∈ S, w p * major τ (edge τ (i+1)) m := by
      refine sum_le_sum fun p hp => ?_
      exact price_le hm hZ' hθ hθ' hτ (hs hp) he (hx p hp).1 (hx p hp).2 hi
        (edge_log hZ ht hR i) hm'
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (major_nonneg ht.le he' hi)

theorem grid_sum (hm : Measure P x w Z) (hZ : 0 < Z) (hZ' : Z ≤ 1)
    (hθ : 0.579 ≤ θ) (hθ' : θ ≤ 0.5801) (hτ : 0.01 ≤ τ)
    (hR : Real.log (Z/τ) + 1/10^10 ≤ R) (hR' : R ≤ 2.25)
    {n : ℕ} (hl : 0.05801 < edge τ n) (hu : edge τ n ≤ 0.1)
    {Fs : Finset (Finset ℕ)} {F : Finset ℕ → ℝ}
    (h : ∀ s ∈ Fs, admissible P x w θ τ F s) :
    (∑ s ∈ Fs, F s) ≤ ∑ i ∈ range n, cell τ R i := by
  let T (i : ℕ) := (firsts P x τ).filter fun p => x p < edge τ i
  have ht : 0 ≤ τ := by linarith
  have hsub : T n = firsts P x τ :=
    filter_eq_self.mpr fun _ hp => lt_of_le_of_lt (mem_filter.mp hp).2.2 hl
  refine (select_sum hm hθ' ht h).trans ?_
  rw [← hsub]
  clear hl hsub
  induction n with
  | zero =>
    have h0 : T 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hp',hpe⟩ := mem_filter.mp hp
      exact not_lt.mpr (mem_filter.mp hp').2.1 (by simpa [edge] using hpe)
    simp [h0]
  | succ n ih =>
    have he := edge_mono ht (Nat.le_succ n)
    have hsub : (T (n+1)).filter (fun p => x p < edge τ n) = T n := by
      ext p
      simp only [T, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans_le he⟩, h.2⟩⟩
    rw [← sum_filter_add_sum_filter_not _ (fun p => x p < edge τ n), hsub, sum_range_succ]
    refine add_le_add (ih (he.trans hu)) (one_cell hm hZ hZ' hθ (by linarith) hτ hR hR' hu ?_ ?_)
    · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
    · intro p hp
      obtain ⟨hp',hn⟩ := mem_filter.mp hp
      exact ⟨le_of_not_gt hn,(mem_filter.mp hp').2.le⟩

end Wang2.Tail
