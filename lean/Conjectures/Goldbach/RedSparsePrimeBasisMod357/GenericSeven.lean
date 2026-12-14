import Mathlib

namespace Sparse

theorem choose_seven (w : ZMod 7 → ℂ) (s : ℝ) (hs : 0 ≤ s)
    (h0 : w 0 = (s:ℂ)) (hz : ∑ k, w k = 0) :
    ∃ k : ZMod 7, k ≠ 0 ∧ s / 6 ≤ ‖w k‖ := by
  let U := (Finset.univ : Finset (ZMod 7)).erase 0
  have hcard : U.card = 6 := by
    simp [U, Finset.card_erase_of_mem]
  have hu : U.Nonempty := Finset.card_pos.mp (by omega)
  have hsum : (∑ k ∈ U, w k) = -(s : ℂ) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← h0]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 7))).trans hz
  by_contra! h
  have hi : (∑ k ∈ U, ‖w k‖) < ∑ _ ∈ U, s / 6 :=
    Finset.sum_lt_sum_of_nonempty hu (fun k hk => h k (Finset.mem_erase.mp hk).1)
  have hh := (norm_sum_le U w).trans_lt hi
  rw [hsum, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Finset.sum_const, nsmul_eq_mul, hcard] at hh
  norm_num at hh
  linarith

end Sparse
