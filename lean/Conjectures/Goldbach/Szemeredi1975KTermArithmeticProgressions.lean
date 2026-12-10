import Mathlib
import Conjectures.Erdos.P792

theorem Conjectures.Goldbach.Szemeredi1975KTermArithmeticProgressions : (letI := Classical.propDecidable;
∀ k : ℕ, 3 ≤ k →
  ∀ δ : ℝ, 0 < δ →
    ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          δ * (N : ℝ) ≤ (A.card : ℝ) →
          ∃ a d : ℕ, 1 ≤ d ∧ ∀ j : Fin k, a + j.val * d ∈ A) := by
  classical
  intro k hk δ hδ
  obtain ⟨N₀, hN₀, h⟩ := Erdos792Support.denseAP hk hδ
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN A hA hcard
  obtain ⟨a, d, hd, hap⟩ := h N hN A hA hcard
  exact ⟨a, d, hd, fun j => hap j.val j.isLt⟩
