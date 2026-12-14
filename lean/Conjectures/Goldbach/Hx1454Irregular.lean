import Mathlib

theorem Conjectures.Goldbach.Hx1454Irregular : (by
  classical
  exact
    ∀ (V : Type) (S : Finset V) (a d : V → ℕ) (D K : ℕ), (∀ z ∈ S, a z ≤ d z ^ 2) → (∀ z ∈ S, D * a z ≤ K) → D * (∑ z ∈ S, a z) ^ 2 ≤ K * (∑ z ∈ S, d z) ^ 2) := by
  intro V S a d D K ha hk
  have localBound (z) (hz : z ∈ S) : D * (a z)^2 ≤ K * (d z)^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (hk z hz) (ha z hz)
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have h := Nat.mul_le_mul (localBound x hx) (localBound y hy)
  by_contra! hn
  have hh := Nat.mul_lt_mul_of_lt_of_lt hn hn
  exact (not_lt_of_ge h) (by convert hh using 1 <;> ring)
