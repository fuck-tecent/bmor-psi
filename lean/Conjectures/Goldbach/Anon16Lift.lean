import Mathlib

theorem Conjectures.Goldbach.Anon16Lift : (by
  classical
  exact
    (∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → 2 ∣ x ∧ ¬ 4 ∣ x) → ∀ p r m k : ℕ, Nat.Prime p → p % 24 = 13 → 2 ≤ r → 0 < m → 0 < k → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^(3*r)+y^(4*m) ≠ z^(p*k)) := by
  intro H p r m k hp hp24 hr hm hk x y z hg hxyz heq
  have hx : x ≠ 0 := by
    intro h
    apply hxyz
    simp [h]
  have hy : y ≠ 0 := by
    intro h
    apply hxyz
    simp [h]
  have hz : z ≠ 0 := by
    intro h
    apply hxyz
    simp [h]
  have hg' : Nat.gcd (Nat.gcd (x^r).natAbs (y^m).natAbs) (z^k).natAbs = 1 := by
    rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : q ∣ Nat.gcd (x.natAbs ^ r) (y.natAbs ^ m) := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqx : q ∣ x.natAbs := hq.dvd_of_dvd_pow (h1.trans (Nat.gcd_dvd_left _ _))
    have hqy : q ∣ y.natAbs := hq.dvd_of_dvd_pow (h1.trans (Nat.gcd_dvd_right _ _))
    have hqz : q ∣ z.natAbs := hq.dvd_of_dvd_pow (hqd.trans (Nat.gcd_dvd_right _ _))
    have hq1 := Nat.dvd_gcd (Nat.dvd_gcd hqx hqy) hqz
    rw [hg] at hq1
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  have hne : x^r * y^m * z^k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hz)
  have heq' : (x^r)^3 + (y^m)^4 = (z^k)^p := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 3, mul_comm m 4, mul_comm k p]
    exact heq
  obtain ⟨h2, h4⟩ := H p hp hp24 (x^r) (y^m) (z^k) hg' hne heq'
  have h2x : (2:ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow h2
  have h4' : (2:ℤ)^2 ∣ x^r := (pow_dvd_pow_of_dvd h2x 2).trans (pow_dvd_pow x hr)
  have e : (4:ℤ) = 2^2 := by norm_num
  apply h4
  rw [e]
  exact h4'
