import Mathlib

theorem Conjectures.TriangleLogSaving.B066 :
    (∀ (K : Set ℂ) (FP : ℂ → ℂ) (FM : ℕ → ℂ → ℂ) (r : ℝ),
      0 < r →
      (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ s ∈ K, ‖FM k s - FP s‖ ≤ ε) →
      (∃ k1 : ℕ, ∀ k : ℕ, k1 ≤ k → ∀ s ∈ K, 2 * r ≤ ‖FM k s‖) →
      ∀ s ∈ K, 2 * r ≤ ‖FP s‖) := by
  intro K FP FM r hr hconv hlow s hs
  by_contra hlt
  push_neg at hlt
  let ε : ℝ := (2 * r - ‖FP s‖) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  rcases hconv ε hε with ⟨k0, hk0⟩
  rcases hlow with ⟨k1, hk1⟩
  let k : ℕ := max k0 k1
  have h1 : ‖FM k s - FP s‖ ≤ ε := hk0 k (le_max_left _ _) s hs
  have h2 : 2 * r ≤ ‖FM k s‖ := hk1 k (le_max_right _ _) s hs
  have h3 : ‖FM k s‖ ≤ ‖FP s‖ + ‖FM k s - FP s‖ := by
    have h := norm_add_le (FP s) (FM k s - FP s)
    have heq : FP s + (FM k s - FP s) = FM k s := by ring
    rwa [heq] at h
  have h4 : 2 * r ≤ ‖FP s‖ + ε := by linarith
  have h5 : ‖FP s‖ + ε = (‖FP s‖ + 2 * r) / 2 := by
    dsimp [ε]
    ring
  linarith
