import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.BealCommon : (by
  classical
  exact
    ∀ x y z : ℕ, (¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) ↔ Nat.gcd (Nat.gcd x y) z = 1)) := by
  intro x y z
  rw [← Nat.coprime_iff_gcd_eq_one, ← not_not (a := Nat.Coprime _ _),
    Nat.Prime.not_coprime_iff_dvd]
  simp only [Nat.dvd_gcd_iff, and_assoc]
