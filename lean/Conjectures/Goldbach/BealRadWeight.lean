import Mathlib

theorem Conjectures.Goldbach.BealRadWeight : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∏ p ∈ (x^a*y^b*z^c).primeFactors, p)^12 ≤ (z^c)^11) := by
  intro x y z a b c hx hy hz ha hb hc he
  -- Taking the radical forgets all three positive exponents.
  have hs : (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow x (by omega), Nat.primeFactors_pow y (by omega),
      Nat.primeFactors_pow z (by omega),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity)]
  rw [hs]
  refine le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity)
    (Nat.prod_primeFactors_dvd (x*y*z))) 12) ?_
  -- At least one exponent contributes weight 3 instead of 4:
  -- the all-cubes case is impossible by Fermat's theorem for exponent three.
  have hh : 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c := by
    by_contra! h
    obtain rfl : a = 3 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne' he
  have w3 (u d : ℕ) (hu : 0 < u) (hd : 3 ≤ d) (he' : u^d ≤ z^c) :
      u^12 ≤ (z^c)^4 := by
    rw [show 12 = 3*4 by decide, pow_mul u]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right hu hd).trans he') 4
  have w4 (u d : ℕ) (hu : 0 < u) (hd : 4 ≤ d) (he' : u^d ≤ z^c) :
      u^12 ≤ (z^c)^3 := by
    rw [show 12 = 4*3 by decide, pow_mul u]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right hu hd).trans he') 3
  have ex : x^a ≤ z^c := he ▸ Nat.le_add_right _ _
  have ey : y^b ≤ z^c := he ▸ Nat.le_add_left _ _
  rw [mul_pow, mul_pow]
  rcases hh with h | h | h
  · have m := Nat.mul_le_mul (Nat.mul_le_mul (w4 x a hx h ex)
      (w3 y b hy hb ey)) (w3 z c hz hc le_rfl)
    rw [← pow_add, ← pow_add] at m
    exact m
  · have m := Nat.mul_le_mul (Nat.mul_le_mul (w3 x a hx ha ex)
      (w4 y b hy h ey)) (w3 z c hz hc le_rfl)
    rw [← pow_add, ← pow_add] at m
    exact m
  · have m := Nat.mul_le_mul (Nat.mul_le_mul (w3 x a hx ha ex)
      (w3 y b hy hb ey)) (w4 z c hz h le_rfl)
    rw [← pow_add, ← pow_add] at m
    exact m
