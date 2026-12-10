import Mathlib

theorem Conjectures.Cuts.Refute1dbd1d1e894386345ea14211 : ¬ (by
    classical
    exact ∀ (b n : ℕ), 2 ≤ b →
      (∃ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧
        n = ∑ i ∈ Finset.range k, f i * b ^ i) ↔
      ∀ d ∈ Nat.digits b n, d ≤ 1) := by
  intro h
  have h1 := h 0 2
  have h2 : (2 : ℕ) ≤ 0 → ∃ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧
      (2 : ℕ) = ∑ i ∈ Finset.range k, f i * (0 : ℕ) ^ i := by
    intro hc
    omega
  have h3 : ∀ d ∈ Nat.digits 0 2, d ≤ 1 := h1.mp h2
  have hmem : (2 : ℕ) ∈ Nat.digits 0 2 := by
    rw [Nat.digits_zero_succ' (by decide)]
    simp
  have h4 : (2 : ℕ) ≤ 1 := h3 2 hmem
  omega
