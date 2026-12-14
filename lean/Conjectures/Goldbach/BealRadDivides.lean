import Mathlib.Data.Nat.Factorization.Basic

theorem Conjectures.Goldbach.BealRadDivides : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∏ p ∈ (x^a*y^b*z^c).primeFactors, p) ∣ x*y*z) := by
  intro x y z a b c hx hy hz ha hb hc _
  have hx' := hx.ne'
  have hy' := hy.ne'
  have hz' := hz.ne'
  have hxa := pow_ne_zero a hx'
  have hyb := pow_ne_zero b hy'
  have hzc := pow_ne_zero c hz'
  have h : (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero hxa hyb) hzc,
        Nat.primeFactors_mul hxa hyb, Nat.primeFactors_pow x (by omega : a ≠ 0),
        Nat.primeFactors_pow y (by omega : b ≠ 0), Nat.primeFactors_pow z (by omega : c ≠ 0),
        Nat.primeFactors_mul (mul_ne_zero hx' hy') hz', Nat.primeFactors_mul hx' hy']
  rw [h]
  exact Nat.prod_primeFactors_dvd _
