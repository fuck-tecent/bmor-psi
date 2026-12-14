import Mathlib

theorem Conjectures.Goldbach.BealRadSupport : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 0 < a → 0 < b → 0 < c → (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors) := by
  intro x y z a b c hx hy hz ha hb hc
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_pow x ha.ne', Nat.primeFactors_pow y hb.ne',
    Nat.primeFactors_pow z hc.ne',
    Nat.primeFactors_mul (by positivity) hz.ne', Nat.primeFactors_mul hx.ne' hy.ne']
