import Mathlib

private theorem helperA3 (n a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : n = a + 3 * b + 9 * c) :
    ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i := by
  refine ⟨3, fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · simp [h0, ha]
    · by_cases h1 : i = 1
      · simp [h1, hb]
      · by_cases h2 : i = 2
        · simp [h2, hc]
        · simp [h0, h1, h2]
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    simp [h0, h1, h2]
  · simp [Finset.sum_range_succ]
    omega

private theorem keyA3 : ∀ n : ℕ, ((∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i) ∧ n ≤ 13) ↔ n ∈ ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by
  intro n
  constructor
  · rintro ⟨⟨k, f, hf, hk, hn⟩, hle⟩
    have hz : ∀ i, 3 ≤ i → f i = 0 := by
      intro i hi
      by_cases hik : i < k
      · have h1 : f i * 3 ^ i ≤ n := by
          rw [hn]
          exact Finset.single_le_sum (f := fun j => f j * 3 ^ j) (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hik)
        have h3 : 3 ^ 3 ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi
        have h4 := hf i
        by_contra hne
        have h5 : f i = 1 := by omega
        rw [h5] at h1
        norm_num at h3
        omega
      · exact hk i (by omega)
    have hs : ∑ i ∈ Finset.range k, f i * 3 ^ i = ∑ i ∈ Finset.range 3, f i * 3 ^ i := by
      have e1 : ∑ i ∈ Finset.range k, f i * 3 ^ i = ∑ i ∈ Finset.range (k + 3), f i * 3 ^ i := by
        apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [hk i hi]
      have e2 : ∑ i ∈ Finset.range 3, f i * 3 ^ i = ∑ i ∈ Finset.range (k + 3), f i * 3 ^ i := by
        apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [hz i hi]
      rw [e1, e2]
    rw [hs] at hn
    simp [Finset.sum_range_succ] at hn
    have a0 := hf 0
    have a1 := hf 1
    have a2 := hf 2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨helperA3 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 3 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 4 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 9 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 10 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 12 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨helperA3 13 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩

theorem Conjectures.Goldbach.R32A3Small : by
    classical
    have A3 : ℕ → Prop := fun n => ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i
    exact ∀ n : ℕ, (A3 n ∧ n ≤ 13) ↔ n ∈ ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by
  exact keyA3
