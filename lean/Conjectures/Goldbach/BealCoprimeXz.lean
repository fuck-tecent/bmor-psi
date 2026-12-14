import Mathlib

theorem Conjectures.Goldbach.BealCoprimeXz : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → Nat.Coprime x z) := by
  intro x y z a b c hx hy hz ha hb hc h hn
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  apply hn
  refine ⟨p, hp, h1, ?_, h2⟩
  have hxa : p ∣ x ^ a := dvd_pow h1 (by omega)
  have hzc : p ∣ z ^ c := dvd_pow h2 (by omega)
  have hsum : p ∣ x ^ a + y ^ b := by
    rw [h]
    exact hzc
  have hyb : p ∣ y ^ b := (Nat.dvd_add_right hxa).mp hsum
  exact hp.dvd_of_dvd_pow hyb
