import Mathlib

theorem Conjectures.TriangleLogSaving.A04d : (∀ (C : ℕ → ℝ) (n : ℕ) (B H : ℝ), 0 ≤ B → 0 < H →
 (∀ j ≤ n, |C j| ≤ B * (n : ℝ)^2) →
 (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n ∧ H < (2 : ℝ)^i),
    |C n - 2 * C (n-2^i) + C (n-2*2^i)| / (2 * (2 : ℝ)^i)) ≤ 4 * B * (n : ℝ)^2 / H) := by
  intro C n B H hB hH hc
  let S := (Finset.range n).filter (fun i => 2 * 2^i ≤ n ∧ H < (2 : ℝ)^i)
  let u := fun i : ℕ => 4 * B * (n:ℝ)^2 / 2^i
  have hu : ∀ i : ℕ, 0 ≤ u i := fun i => by unfold u; positivity
  have diff : ∀ i : ℕ, u i - u (i+1) = 4 * B * (n:ℝ)^2 / (2 * (2:ℝ)^i) := by
    intro i
    unfold u
    rw [pow_succ]
    ring
  have hstep : ∀ i : ℕ, |C n - 2*C (n-2^i) + C (n-2*2^i)| / (2 * (2:ℝ)^i) ≤
      u i - u (i+1) := by
    intro i
    rw [diff]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ := abs_le.mp (hc n le_rfl)
    have h₂ := abs_le.mp (hc (n-2^i) (Nat.sub_le _ _))
    have h₃ := abs_le.mp (hc (n-2*2^i) (Nat.sub_le _ _))
    apply abs_le.mpr
    constructor <;> linarith
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm : m ∈ S := S.min'_mem hs
    obtain ⟨hmn, _, hpow⟩ := Finset.mem_filter.mp hm
    have hmn' := Finset.mem_range.mp hmn
    have sub : S ⊆ Finset.Ico m n := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨S.min'_le i hi, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
    calc
      _ ≤ ∑ i ∈ S, (u i - u (i+1)) := Finset.sum_le_sum fun i _ => hstep i
      _ ≤ ∑ i ∈ Finset.Ico m n, (u i - u (i+1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg sub
        intro i _ _
        rw [diff]
        positivity
      _ = u m - u n := by
        have ht := Finset.sum_Ico_sub (fun i => -u i) hmn'.le
        simp only [neg_sub_neg] at ht
        exact ht
      _ ≤ u m := sub_le_self _ (hu n)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hH hpow.le
  · unfold S at hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity
