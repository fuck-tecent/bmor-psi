import Mathlib

theorem Conjectures.Erdos.BealStepDivisor : ((let sum3 := fun X Y Z : ℕ => X+Y=Z ∨ X+Z=Y ∨ Y+Z=X; ∀ a b c d : ℕ, sum3 (a^5) (b^11) (c^3) → (d ∣ a → ((c^3) % (d^5) = (b^11) % (d^5) ∨ d^5 ∣ c^3+b^11)) ∧ (d ∣ c → ((a^5) % (d^3) = (b^11) % (d^3) ∨ d^3 ∣ a^5+b^11)))) := by
  intro sum3 a b c d hsum
  constructor
  · intro hda
    rcases hda with ⟨q, rfl⟩
    have hd5 : (d * q) ^ 5 = d ^ 5 * q ^ 5 := Nat.mul_pow d q 5
    rcases hsum with h1 | h2 | h3
    · left; rw [← h1, hd5, Nat.mul_add_mod]
    · left; rw [← h2, hd5, Nat.mul_add_mod]
    · right; rw [Nat.add_comm]; exact ⟨q ^ 5, h3.trans hd5⟩
  · intro hdc
    rcases hdc with ⟨q, rfl⟩
    have hd3 : (d * q) ^ 3 = d ^ 3 * q ^ 3 := Nat.mul_pow d q 3
    rcases hsum with h1 | h2 | h3
    · right; exact ⟨q ^ 3, h1.trans hd3⟩
    · left; rw [← h2, Nat.add_comm (a ^ 5), hd3, Nat.mul_add_mod]
    · left; rw [← h3, Nat.add_comm (b ^ 11), hd3, Nat.mul_add_mod]
