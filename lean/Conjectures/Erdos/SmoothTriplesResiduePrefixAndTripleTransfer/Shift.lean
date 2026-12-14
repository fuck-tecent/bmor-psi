import Mathlib

namespace ST

theorem shift (x y : ℕ → ℤ) (hz : x 0=y 0) (M h : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, |x (n-h)-y (n-h)|) ≤ ∑ n ∈ Finset.Icc 1 M, |x n-y n| := by
  let T := (Finset.Icc 1 M).filter fun n => h < n
  have inj : Set.InjOn (fun n : ℕ => n-h) (T : Set ℕ) := by
    intro i hi j hj he
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    dsimp at he
    omega
  calc
    _ = ∑ n ∈ T, |x (n-h)-y (n-h)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hn
      have hs : i ≤ h := le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨hi,hlt⟩)
      simp [Nat.sub_eq_zero_of_le hs, hz]
    _ = ∑ n ∈ T.image (fun n => n-h), |x n-y n| := by rw [Finset.sum_image inj]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hu⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr (by omega)

end ST
