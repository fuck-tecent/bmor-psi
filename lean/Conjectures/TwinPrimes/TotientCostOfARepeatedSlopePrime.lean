import Mathlib

theorem Conjectures.TwinPrimes.TotientCostOfARepeatedSlopePrime : (by
  classical
  exact
    ∀ r M b : ℕ, r.Prime → 3 < r → 0 < M → Nat.Coprime M 6 → (b = 1 ∨ b = 3) →
      let m := Nat.lcm 6 (r*(b*M))
      m = 6*r*M ∧ Nat.totient (b*M) = Nat.totient b * Nat.totient M ∧
      (if r ∣ M then r-1 else 1) * Nat.totient m =
        (if r ∣ M then r else 1) * Nat.totient (6*r) * Nat.totient M) := by
  classical
  intro r M b hr hr3 _ hM hb
  dsimp only
  have hb6 : b ∣ 6 := by rcases hb with rfl | rfl <;> decide
  have hr6 : Nat.Coprime 6 r := by
    apply Nat.Coprime.symm
    rw [hr.coprime_iff_not_dvd]
    intro h
    change r ∣ 2 * 3 at h
    rcases hr.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
  have hc := hr6.mul_right hM.symm
  have hm : Nat.lcm 6 (r * (b * M)) = 6 * r * M := by
    rw [mul_assoc 6 r, mul_left_comm r b]
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right _ _) (mul_dvd_mul_right hb6 _)
    · exact hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _))
  refine ⟨hm, Nat.totient_mul (Nat.Coprime.of_dvd_left hb6 hM.symm), ?_⟩
  rw [hm, mul_assoc 6 r, Nat.totient_mul hc, Nat.totient_mul hr6]
  by_cases h : r ∣ M
  · rw [ite_eq_left h, ite_eq_left h, Nat.totient_mul_of_dvd h, Nat.totient_prime hr]
    ring
  · rw [ite_eq_right h, ite_eq_right h, Nat.totient_mul (hr.coprime_iff_not_dvd.mpr h)]
    ring
