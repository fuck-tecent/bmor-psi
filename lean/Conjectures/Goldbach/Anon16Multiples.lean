import Mathlib

theorem Conjectures.Goldbach.Anon16Multiples : (by
  classical
  exact
    (∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 ≠ z^17) → ∀ r m k : ℕ, 0 < r → 0 < m → 0 < k → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^(3*r) + y^(4*m) ≠ z^(17*k)) := by
  intro h r m k hr hm hk x y z hg hxyz
  obtain ⟨hxy, hz⟩ := mul_ne_zero_iff.mp hxyz
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  have hcop : Nat.gcd (Nat.gcd (x ^ r).natAbs (y ^ m).natAbs) (z ^ k).natAbs = 1 := by
    rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hdvd
    have h1 : p ∣ x.natAbs := hp.dvd_of_dvd_pow
      ((hdvd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
    have h2 : p ∣ y.natAbs := hp.dvd_of_dvd_pow
      ((hdvd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _))
    have h3 : p ∣ z.natAbs := hp.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_right _ _))
    have h4 : p ∣ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
    rw [hg] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have hne : x ^ r * y ^ m * z ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hz)
  have key := h (x ^ r) (y ^ m) (z ^ k) hcop hne
  rw [pow_mul', pow_mul', pow_mul']
  exact key
