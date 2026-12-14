import Mathlib

theorem Conjectures.Goldbach.BealUnitResult : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → 2 ≤ z) := by
  intro x y z a b c hx hy hz ha hb hc h
  by_contra hcon
  have hz1 : z = 1 := by omega
  subst hz1
  rw [one_pow] at h
  have h1 : 0 < x ^ a := pow_pos hx a
  have h2 : 0 < y ^ b := pow_pos hy b
  linarith
