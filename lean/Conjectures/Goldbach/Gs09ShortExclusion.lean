import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs09ShortExclusion : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    let S := fun r k : ℕ => (Finset.Ico 2 k).filter (fun a => W r k a)
    ∀ r k : ℕ, Nat.Prime r → 2≤k → ∀ a∈S r k, a+1∉S r k) := by
  intro Q W S r k _ hk a ha hb
  have high : 4 * (r - Q r (a+1)) < r := (Finset.mem_filter.mp ha).2.2.2
  have low : k * Q r (a+1) < r := (Finset.mem_filter.mp hb).2.2.1
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (Q r (a+1)) hk) low
  omega
