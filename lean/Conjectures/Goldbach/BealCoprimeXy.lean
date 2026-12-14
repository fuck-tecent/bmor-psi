import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.BealCoprimeXy : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → Nat.Coprime x y) := by
  intro x y z a b c _ _ _ ha hb _ heq hprim
  by_contra h
  obtain ⟨p, hp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  apply hprim
  refine ⟨p, hp, hx, hy, hp.dvd_of_dvd_pow (n := c) ?_⟩
  rw [← heq]
  exact Nat.dvd_add (dvd_pow hx (by omega)) (dvd_pow hy (by omega))
