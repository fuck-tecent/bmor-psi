import Mathlib

theorem Conjectures.Goldbach.BealCoprimeYz : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → Nat.Coprime y z) := by
  intro x y z a b c _ _ _ _ hb hc h hno
  by_contra hnc
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
  have hy : p ∣ y := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hz : p ∣ z := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hyb : p ∣ y ^ b := dvd_pow hy (by omega)
  have hzc : p ∣ z ^ c := dvd_pow hz (by omega)
  have hxa : p ∣ x ^ a := (Nat.dvd_add_left hyb).mp (h.symm ▸ hzc)
  exact hno ⟨p, hp, hp.dvd_of_dvd_pow hxa, hy, hz⟩
