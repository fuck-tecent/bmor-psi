import Mathlib
import Conjectures.Erdos.Oai14Beal

theorem Conjectures.Goldbach.BealFull : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) := by
  exact Conjectures.Erdos.Oai14Beal
