import Mathlib

theorem Conjectures.Cuts.Refutef9a06ba24cc4f87525d48e89 : ¬ (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), 0 ∈ B →
      (∀ b ∈ B, b ≠ 0 → IsUnit b) →
      (Finset.image₂ (· + ·) A B).card ≥ min p (A.card + B.card - 1)) := by
  intro h
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hspec := h 2 (∅ : Finset (ZMod 2)) ({0, 1} : Finset (ZMod 2))
    (by simp)
    (by
      intro b hb hb0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact absurd rfl hb0
      · exact isUnit_one)
  have hcard : ({0, 1} : Finset (ZMod 2)).card = 2 :=
    Finset.card_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)
  simp only [Finset.image₂_empty_left, Finset.card_empty, hcard] at hspec
  omega
