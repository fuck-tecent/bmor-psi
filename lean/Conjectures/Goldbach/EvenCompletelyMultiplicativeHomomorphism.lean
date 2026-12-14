import Mathlib

theorem Conjectures.Goldbach.EvenCompletelyMultiplicativeHomomorphism : (by
    classical
    exact
      ∀ (m : ℕ), Odd m → ∀ (f : ℕ →* (ℤˣ)),
        (∀ u, u < m → Nat.Coprime u m → f u = f (m - u)) →
          ∀ u v, u < m → v < m → Nat.Coprime u m → Nat.Coprime v m →
            f ((u * v) % m) = f u * f v) := by
  intro m _ f _ u v _ _ _ _
  have key : ∀ n : ℕ, f n = 1 := by
    intro n
    have h : f 0 = f 0 * f n := by rw [← map_mul, zero_mul]
    exact mul_left_cancel (h.symm.trans (mul_one (f 0)).symm)
  rw [key, key, key, mul_one]
