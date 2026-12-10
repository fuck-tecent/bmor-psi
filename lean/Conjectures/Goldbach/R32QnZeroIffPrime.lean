import Mathlib

theorem Conjectures.Goldbach.R32QnZeroIffPrime : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → (Q n 0 ↔ n.Prime)) := by
  dsimp only
  intro n _ hn
  have : Fact (1 < n) := ⟨hn⟩
  constructor
  · rintro (hu | ⟨p, hp, hpn, he⟩)
    · exact (not_isUnit_zero hu).elim
    · have hnp := (ZMod.natCast_eq_zero_iff p n).mp he
      exact Nat.dvd_antisymm hpn hnp ▸ hp
  · intro hp
    exact Or.inr ⟨n, hp, dvd_rfl, (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl⟩
