import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS08 : (by
    classical
    exact ∀ (n K : ℕ),
      ((Finset.Icc 1 K).filter (fun k => ∃ p : ℕ, p.Prime ∧ n = p + 2 ^ k)).card ≤ K) := by
  classical
  intro n K
  calc ((Finset.Icc 1 K).filter (fun k => ∃ p : ℕ, p.Prime ∧ n = p + 2 ^ k)).card
      ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
    _ = K := by rw [Nat.card_Icc]; omega
