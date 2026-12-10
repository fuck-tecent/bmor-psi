import Mathlib

theorem Conjectures.Cuts.Refutef6438b5351e674f58f8369ba : ¬ (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n k : ℕ) [NeZero n], 2 ≤ n → Even n → Odd k →
      (¬ ∃ x y : ZMod n, Q n x ∧ Q n y ∧ x + y = (k : ZMod n)) ↔ ¬ Q n ((k : ZMod n) - 2)) := by
  intro h
  dsimp only at h
  have hn : ¬ Even (3 : ℕ) := by decide
  have hleft : 2 ≤ (3 : ℕ) → Even (3 : ℕ) → Odd (0 : ℕ) →
      ¬ ∃ x y : ZMod 3,
        (IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ 3 ∧ (p : ZMod 3) = x) ∧
          (IsUnit y ∨ ∃ p : ℕ, p.Prime ∧ p ∣ 3 ∧ (p : ZMod 3) = y) ∧ x + y = (0 : ZMod 3) :=
    fun _ he _ => (hn he).elim
  have hright := (h 3 0).mp hleft
  have hEq : ((0 : ZMod 3) - 2) = 1 := by decide
  have hu : IsUnit ((0 : ZMod 3) - 2) := hEq.symm ▸ isUnit_one
  exact hright (Or.inl hu)
