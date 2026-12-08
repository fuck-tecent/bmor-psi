import Mathlib

theorem Conjectures.Goldbach.R20FnCoefficientZeroBelowSix : (by
    classical
    exact ∀ (N m : ℕ), 0 < m → m < 6 → (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).coeff m = 0) := by
  classical
  intro N m hm0 hm6
  rw [← Polynomial.lcoeff_apply (R := ℤ) m, map_sum]
  apply Finset.sum_eq_zero
  intro k _hk
  rw [Polynomial.lcoeff_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [zero_mul, pow_zero, mul_one]
    have hc : (∑ n ∈ Finset.Icc 1 (N - 1),
        Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0)) ^ 2 =
        Polynomial.C ((∑ n ∈ Finset.Icc 1 (N - 1),
          if n.Prime ∧ Odd n then (1 : ℤ) else 0) ^ 2) := by
      simp
    rw [hc, Polynomial.coeff_C]
    simp [hm0.ne']
  · rw [sq, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro xy hxy
    have hxy_sum : xy.1 + xy.2 = m := by simpa using hxy
    have hcoeff_zero : ∀ j : ℕ, j < 3 →
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)).coeff j = 0 := by
      intro j hj
      rw [← Polynomial.lcoeff_apply (R := ℤ) j, map_sum]
      apply Finset.sum_eq_zero
      intro n _hn
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hprime hjkn
      · have h3 : 3 ≤ n := by
          have h2 := hprime.1.two_le
          rcases hprime.2 with ⟨t, ht⟩
          omega
        have hkn3 : 3 ≤ k * n := by nlinarith
        omega
      · simp
      · simp
      · simp
    rcases lt_or_ge xy.1 3 with h1 | h1
    · rw [hcoeff_zero xy.1 h1, zero_mul]
    · have h2 : xy.2 < 3 := by omega
      rw [hcoeff_zero xy.2 h2, mul_zero]
