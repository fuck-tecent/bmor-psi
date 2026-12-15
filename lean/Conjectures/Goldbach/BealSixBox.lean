import Mathlib
import Conjectures.Erdos.Oai14Beal

theorem Conjectures.Goldbach.BealSixBox : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    let M := T 6 (10^15*13)
    ∀ x y z a b c : ℕ, x ≤ M → y ≤ M → z ≤ M → a ≤ M → b ≤ M → c ≤ M → 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) := by
  dsimp only
  intro x y z a b c _ _ _ _ _ _ hx hy hz ha hb hc h
  exact Conjectures.Erdos.Oai14Beal x y z a b c hx hy hz ha hb hc h
