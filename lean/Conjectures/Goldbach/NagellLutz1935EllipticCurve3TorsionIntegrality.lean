import Mathlib

theorem Conjectures.Goldbach.NagellLutz1935EllipticCurve3TorsionIntegrality : (letI := Classical.propDecidable;
∀ (A B : ℤ) (x y : ℚ),
  4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
  y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) →
  3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0 →
  ∃ (X Y : ℤ), x = (X : ℚ) ∧ y = (Y : ℚ) ∧ (Y ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2)) := by
  intro A B x y _ hy hx
  -- Step 1: `x` is an integer (rational root argument for the 3-division polynomial).
  have hn : (x.num : ℚ) = x * (x.den : ℚ) := (Rat.mul_den_eq_num x).symm
  have hq : 3 * (x.num : ℚ) ^ 4 + 6 * (A : ℚ) * (x.num : ℚ) ^ 2 * (x.den : ℚ) ^ 2
      + 12 * (B : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 3 - (A : ℚ) ^ 2 * (x.den : ℚ) ^ 4 = 0 := by
    rw [hn]; linear_combination (x.den : ℚ) ^ 4 * hx
  have hz : 3 * x.num ^ 4 + 6 * A * x.num ^ 2 * (x.den : ℤ) ^ 2
      + 12 * B * x.num * (x.den : ℤ) ^ 3 - A ^ 2 * (x.den : ℤ) ^ 4 = 0 := by
    exact_mod_cast hq
  have hc : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := x.reduced
    simpa [Int.gcd, Nat.Coprime] using h
  have h1 : (x.den : ℤ) ∣ 3 * x.num ^ 4 :=
    ⟨-(6 * A * x.num ^ 2 * (x.den : ℤ) + 12 * B * x.num * (x.den : ℤ) ^ 2
        - A ^ 2 * (x.den : ℤ) ^ 3), by linear_combination hz⟩
  have h3 : (x.den : ℤ) ∣ 3 := (hc.symm.pow_right (n := 4)).dvd_of_dvd_mul_right h1
  have h3n : x.den ∣ 3 := by exact_mod_cast h3
  have hden : x.den = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp h3n with h | h
    · exact h
    · exfalso
      rw [h] at hz hc
      push_cast at hz
      have h9 : x.num ^ 4 = 3 * (-(6 * A * x.num ^ 2) - 36 * B * x.num + 9 * A ^ 2) := by
        linarith
      have hdv : (3 : ℤ) ∣ x.num ^ 4 := ⟨_, h9⟩
      have hdv' : (3 : ℤ) ∣ x.num := Int.prime_three.dvd_of_dvd_pow hdv
      have hu : IsUnit (3 : ℤ) := hc.isUnit_of_dvd' hdv' (by norm_num)
      have := Int.isUnit_iff.mp hu
      omega
  have hxX : x = (x.num : ℚ) := ((Rat.den_eq_one_iff x).mp hden).symm
  -- Step 2: `y` is an integer since `y ^ 2` is.
  have hy' : y ^ 2 = ((x.num ^ 3 + A * x.num + B : ℤ) : ℚ) := by
    push_cast; rw [← hxX]; exact hy
  have hyd : y.den = 1 := by
    have h1 : (y ^ 2).den = 1 := by rw [hy']; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    exact (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  have hyY : y = (y.num : ℚ) := ((Rat.den_eq_one_iff y).mp hyd).symm
  -- Step 3: the discriminant identity.
  have hyZ : y.num ^ 2 = x.num ^ 3 + A * x.num + B := by
    have : ((y.num ^ 2 : ℤ) : ℚ) = ((x.num ^ 3 + A * x.num + B : ℤ) : ℚ) := by
      rw [← hy']; push_cast; rw [← hyY]
    exact_mod_cast this
  have hxZ : 3 * x.num ^ 4 + 6 * A * x.num ^ 2 + 12 * B * x.num - A ^ 2 = 0 := by
    have : ((3 * x.num ^ 4 + 6 * A * x.num ^ 2 + 12 * B * x.num - A ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast; rw [← hxX]; exact hx
    exact_mod_cast this
  refine ⟨x.num, y.num, hxX, hyY, ⟨9 * x.num ^ 3 + 21 * A * x.num + 27 * B, ?_⟩⟩
  linear_combination (-(9 * x.num ^ 3 + 21 * A * x.num + 27 * B)) * hyZ
    - (3 * x.num ^ 2 + 4 * A) * hxZ
