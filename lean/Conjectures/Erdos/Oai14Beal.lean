import Conjectures.Erdos.Oai14Beal.Conjecture

theorem Conjectures.Erdos.Oai14Beal : (
by
  classical
  exact
    ∀ x y z i j k : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ i → 3 ≤ j → 3 ≤ k →
    x^i + y^j = z^k → ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z
) := by
  exact OAI.NumberTheory.Beal.conjecture
