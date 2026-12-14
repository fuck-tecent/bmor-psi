import Mathlib

theorem Conjectures.Goldbach.Lubell1966LymAntichainInequality : (letI := Classical.propDecidable;
∀ (n : ℕ) (F : Finset (Finset (Fin n))),
  (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) →
  (∑ A ∈ F, (1 : ℝ) / (Nat.choose n A.card : ℝ)) ≤ 1) := by
  intro n F hF
  have h : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))) := by
    intro A hA B hB hne
    exact fun hsub => hne (hF A hA B hB hsub)
  have h2 := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) (𝒜 := F) h
  simpa [one_div] using h2
