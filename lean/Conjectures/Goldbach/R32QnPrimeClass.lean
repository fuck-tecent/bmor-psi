import Mathlib

theorem Conjectures.Goldbach.R32QnPrimeClass : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n p : ℕ) [NeZero n], p.Prime → p ∣ n → Q n (p : ZMod n)) := by
  intro Q n p inst hp hpn
  dsimp only [Q]
  exact Or.inr ⟨p, hp, hpn, rfl⟩
