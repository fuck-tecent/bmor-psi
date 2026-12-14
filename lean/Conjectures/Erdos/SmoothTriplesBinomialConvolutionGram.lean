import Mathlib

private theorem orderedBinomialGram (N M j l : ℕ) (hjl : j ≤ l) (hl : l ≤ N) :
    let c := fun k i : ℕ => if i ≤ k then M.choose (k - i) else 0
    (∑ k ∈ Finset.range (N + M + 1), c k j * c k l) =
      (2 * M).choose (M + (l - j)) := by
  intro c
  calc
    _ = ∑ k ∈ Finset.range (j + (M + (l - j)).succ), c k j * c k l := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      rw [Finset.mem_range] at hk
      have hz : M.choose (k - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [c, hz]
    _ = _ := by
      have hz : (∑ k ∈ Finset.range j, c k j * c k l) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp [c, Nat.not_le_of_lt (Finset.mem_range.mp hk)]
      rw [Finset.sum_range_add, hz, zero_add, two_mul, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      change c (j + t) j * c (j + t) l = M.choose t * M.choose (M + (l - j) - t)
      by_cases h : l ≤ j + t
      · have he : M + (l - j) - t = M - (j + t - l) := by omega
        rw [he, Nat.choose_symm (show j + t - l ≤ M by omega)]
        simp [c, h]
      · have he : M.choose (M + (l - j) - t) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [c, h, he]

theorem Conjectures.Erdos.SmoothTriplesBinomialConvolutionGram : (by
  classical
  exact ∀ (N M : ℕ) (J : Finset ℕ) (a : ℕ → ℝ), J ⊆ Finset.range (N + 1) →
    let wt := fun k j : ℕ =>
      if j ≤ k then ((Nat.choose M (k - j) : ℕ) : ℝ) / 2 ^ M else 0
    (∑ k ∈ Finset.range (N + M + 1), (∑ j ∈ J, wt k j * a j) ^ 2) =
      (∑ j ∈ J, ∑ l ∈ J,
        ((Nat.choose (2 * M) (M + (j - l) + (l - j)) : ℕ) : ℝ) * a j * a l) / 4 ^ M) := by
  intro N M J a hJ wt
  let c := fun k i : ℕ => if i ≤ k then M.choose (k - i) else 0
  have hw (k i : ℕ) : wt k i = (c k i : ℝ) / 2 ^ M := by
    by_cases h : i ≤ k <;> simp [wt, c, h]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l hl
  have hgram : (∑ k ∈ Finset.range (N + M + 1), c k j * c k l) =
      (2 * M).choose (M + (j - l) + (l - j)) := by
    rcases le_total j l with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
      exact orderedBinomialGram N M j l h (Finset.mem_range_succ_iff.mp (hJ hl))
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
      calc
        _ = ∑ k ∈ Finset.range (N + M + 1), c k l * c k j :=
          Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
        _ = _ := orderedBinomialGram N M l j h (Finset.mem_range_succ_iff.mp (hJ hj))
  rw [← hgram, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hp : (4 : ℝ) ^ M = 2 ^ M * 2 ^ M := by
    rw [← mul_pow]
    norm_num
  rw [hw, hw, Nat.cast_mul, hp, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev]
  ring
