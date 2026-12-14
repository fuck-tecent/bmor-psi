import Mathlib

theorem Conjectures.Goldbach.FctLocal : (by
  classical
  exact
    ∀ x y z k : ℕ, 5 ≤ k → Nat.Coprime x y → x^2+y^4=z^k → Odd z) := by
  intro x y z k hk hcop h
  rcases Nat.even_or_odd z with hz | hz
  · exfalso
    have h4 : 4 ∣ x^2 + y^4 := by
      rw [h]
      have h2 : 2 ∣ z := even_iff_two_dvd.mp hz
      have h2k := pow_dvd_pow_of_dvd h2 k
      have h44 : (4:ℕ) = 2^2 := by norm_num
      rw [h44]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) h2k
    have h0 : (x^2 + y^4) % 4 = 0 := by omega
    have hg : Nat.gcd x y = 1 := hcop
    have hcop2 : ¬ (x % 2 = 0 ∧ y % 2 = 0) := by
      rintro ⟨h1, h2⟩
      have h3 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
      rw [hg] at h3
      omega
    have hx4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hy4 : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hx : x^2 % 4 = (x % 4)^2 % 4 := Nat.pow_mod x 2 4
    have hy : y^4 % 4 = (y % 4)^4 % 4 := Nat.pow_mod y 4 4
    interval_cases hxc : x % 4 <;> interval_cases hyc : y % 4 <;>
      simp only [Nat.reducePow, Nat.reduceMod] at hx hy <;> omega
  · exact hz
