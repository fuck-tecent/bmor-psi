import Mathlib

theorem Conjectures.Erdos.E66DyadicPrefixStitching : (by
    classical
    exact ∀ (a : ℕ → ℝ) (err : ℕ → ℝ),
      (∀ j : ℕ, 0 ≤ err j) →
      Filter.Tendsto err Filter.atTop (nhds 0) →
      (∃ i₀ : ℕ, ∀ (i x : ℕ), i₀ ≤ i → 2 ^ i ≤ x → x ≤ 2 ^ (i + 1) →
        |Finset.sum (Finset.Ico (2 ^ i) x) a| ≤
          err i * Real.sqrt ((2 : ℝ) ^ i * ((i : ℝ) + 1))) →
      ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ (j x : ℕ), J ≤ j → x ≤ 2 ^ j →
        |Finset.sum (Finset.range x) a| ≤
          ε * Real.sqrt ((2 : ℝ) ^ j * ((j : ℝ) + 1))) := by
  rintro a err _ he ⟨i₀,h⟩ ε hε
  let F (j : ℕ) := Real.sqrt ((2 : ℝ)^j * ((j : ℝ)+1))
  have fp (j : ℕ) : 0 ≤ F j := Real.sqrt_nonneg _
  have fs (j : ℕ) : (F j)^2 = (2:ℝ)^j * ((j:ℝ)+1) := Real.sq_sqrt (by positivity)
  have step (j : ℕ) : 4 * F j ≤ 3 * F (j+1) := by
    have hh := fs (j+1)
    rw [pow_succ (2:ℝ) j, Nat.cast_add, Nat.cast_one] at hh
    have hs : (4 * F j)^2 ≤ (3 * F (j+1))^2 := by
      nlinarith [fs j, mul_nonneg (show (0:ℝ) ≤ 2^j by positivity) (Nat.cast_nonneg (α := ℝ) j),
        show (0:ℝ) ≤ 2^j by positivity]
    nlinarith [fp j,fp (j+1)]
  obtain ⟨i,hi⟩ := Filter.eventually_atTop.mp (he.eventually (gt_mem_nhds (show (0:ℝ) < ε/6 by positivity)))
  let I := max i i₀
  let C := ∑ t ∈ Finset.range (2^I), |a t|
  have bound : ∀ j ≥ I, ∀ x ≤ 2^j, |∑ t ∈ Finset.range x, a t| ≤ C + ε/2 * F j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro x hx
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (fp I)))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hx) (fun _ _ _ => abs_nonneg _)
    | succ j hj ih =>
      intro x hx
      have grow : ε/2 * F j + ε/6 * F j ≤ ε/2 * F (j+1) := by
        nlinarith [mul_le_mul_of_nonneg_left (step j) hε.le]
      rcases le_total x (2^j) with ha|ha
      · linarith [ih x ha,mul_nonneg (show (0:ℝ) ≤ ε/6 by positivity) (fp j)]
      have herr : err j < ε/6 := hi j ((le_max_left _ _).trans hj)
      have ht : |(Finset.Ico (2^j) x).sum a| ≤ ε/6 * F j := (h j x ((le_max_right _ _).trans hj) ha hx).trans (mul_le_mul_of_nonneg_right herr.le (fp j))
      rw [← Finset.sum_range_add_sum_Ico a ha]
      apply (abs_add_le _ _).trans
      linarith [ih (2^j) le_rfl]
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((2*C/ε)^2) (by norm_num : (1:ℝ)<2)
  refine ⟨max I J,?_⟩
  intro j x hj hx
  have hj' : (2*C/ε)^2 ≤ (2:ℝ)^j := hJ.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsq : (2*C/ε)^2 ≤ (F j)^2 := by
    rw [fs]; exact hj'.trans (le_mul_of_one_le_right (by positivity) (by simp))
  have hC : 2*C/ε ≤ F j := by nlinarith [fp j]
  rw [div_le_iff₀ hε] at hC
  apply (bound j ((le_max_left _ _).trans hj) x hx).trans
  change C + ε/2 * F j ≤ ε * F j
  linarith
