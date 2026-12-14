import Mathlib
theorem Conjectures.Goldbach.FctDenominator : (by
  classical
  exact
    ∀ (v w : ℤ) (k : ℕ), 7 ≤ k → w ≠ 0 → IsCoprime v w →
    (-(v : ℚ)/((w : ℚ)^(k/6))^2).den = (w.natAbs^(k/6))^2) := by
  intro v w k hk hw hcop
  have hcop' : Nat.Coprime v.natAbs w.natAbs := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp hcop
    rwa [Int.gcd_def] at h
  have hpos : (0 : ℤ) < w ^ (2 * (k / 6)) := by
    have hne : w ^ (k / 6) ≠ 0 := pow_ne_zero _ hw
    have he : w ^ (2 * (k / 6)) = w ^ (k / 6) * w ^ (k / 6) := by
      rw [mul_comm, pow_mul, pow_two]
    rw [he]
    exact mul_self_pos.mpr hne
  have hcop2 : Nat.Coprime (-v).natAbs (w ^ (2 * (k / 6))).natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_pow]
    exact Nat.Coprime.pow_right _ hcop'
  have hden := Rat.den_div_eq_of_coprime (a := -v) (b := w ^ (2 * (k / 6))) hpos hcop2
  have hq : (-(v : ℚ)/((w : ℚ)^(k/6))^2) = ((-v : ℤ) / (w ^ (2*(k/6)) : ℤ) : ℚ) := by
    push_cast
    rw [← pow_mul, mul_comm (k / 6) 2]
  rw [hq]
  have hden' : ((-v : ℤ) / (w ^ (2*(k/6)) : ℤ) : ℚ).den = (w ^ (2*(k/6))).natAbs := by
    have h1 := congrArg Int.natAbs hden
    simpa using h1
  rw [hden', Int.natAbs_pow, mul_comm 2 (k / 6), pow_mul]
