import Conjectures.Goldbach.Anon03Single.AsSub

/-!
One coordinate of a weighted product of prime pools. A small subset is
estimated by subtracting its complement from the whole pool. Two sign
classes for each of the real and imaginary parts account for the rest.
-/

open Finset
noncomputable section
namespace ASingle

private lemma scalar_variation (s : Finset ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ t ⊆ s, |∑ p ∈ t, f p| ≤ C) :
    ∑ p ∈ s, |f p| ≤ C + C := by
  rw [← sum_filter_add_sum_filter_not s (fun p => 0 ≤ f p)]
  apply add_le_add
  · exact (sum_congr rfl fun p hp => abs_of_nonneg (mem_filter.mp hp).2).trans_le
      ((le_abs_self _).trans (hf _ (filter_subset _ _)))
  · refine (sum_congr rfl fun p hp =>
      abs_of_neg (lt_of_not_ge (mem_filter.mp hp).2)).trans_le ?_
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (hf _ (filter_subset _ _))

lemma pad_scalar (s : Finset ℕ) (σ r : ℕ → ℂ) (hσ : ∀ p, ‖σ p‖ ≤ 1)
    (B : ℝ) (hs : (1 / 4 : ℝ) ≤ ∑ p ∈ s, (1 : ℝ) / p)
    (h : ∀ t ⊆ s, (1 / 8 : ℝ) ≤ ∑ p ∈ t, (1 : ℝ) / p → ‖∑ p ∈ t, r p‖ ≤ B) :
    ‖∑ p ∈ s, σ p * r p‖ ≤ 8 * B := by
  have hall := h s (Subset.refl _) (by linarith only [hs])
  have hB := (norm_nonneg _).trans hall
  have hsub (t : Finset ℕ) (ht : t ⊆ s) : ‖∑ p ∈ t, r p‖ ≤ 2 * B := by
    by_cases hm : (1 / 8 : ℝ) ≤ ∑ p ∈ t, (1 : ℝ) / p
    · exact (h t ht hm).trans (by linarith only [hB])
    have hc : (1 / 8 : ℝ) ≤ ∑ p ∈ s \ t, (1 : ℝ) / p := by
      rw [sum_sdiff_eq_sub ht]
      linarith only [hs,hm]
    have he : (∑ p ∈ t, r p) = (∑ p ∈ s, r p) - ∑ p ∈ s \ t, r p := by
      rw [sum_sdiff_eq_sub ht,sub_sub_cancel]
    rw [he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hall (h _ sdiff_subset hc))
  have hr := scalar_variation s (fun p => (r p).re) (2*B) (fun t ht => by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (hsub t ht))
  have hi := scalar_variation s (fun p => (r p).im) (2*B) (fun t ht => by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (hsub t ht))
  calc
    _ ≤ ∑ p ∈ s, ‖σ p * r p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ s, (|(r p).re| + |(r p).im|) := by
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hσ p)).trans
        (Complex.norm_le_abs_re_add_abs_im _)
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [hr,hi]

end ASingle
end
