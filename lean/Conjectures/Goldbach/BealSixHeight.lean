import Mathlib
import Conjectures.Goldbach.BealAbcEffective
import Conjectures.Goldbach.BealAbcTransfer

theorem Conjectures.Goldbach.BealSixHeight : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → z^c ≤ T 6 (10^15*13)) := by
  exact Conjectures.Goldbach.BealAbcTransfer _ Conjectures.Goldbach.BealAbcEffective
