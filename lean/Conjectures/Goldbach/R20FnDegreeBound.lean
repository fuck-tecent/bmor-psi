import Mathlib

theorem Conjectures.Goldbach.R20FnDegreeBound : (by
    classical
    exact ∀ (N : ℕ), (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).natDegree ≤ 2 * (N - 1) ^ 2) := by
  intro N
  let s : Finset ℕ := Finset.Icc 1 (N - 1)
  let P : ℕ → Prop := fun n => n.Prime ∧ Odd n
  have hinner : ∀ k : ℕ,
      (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
        (Polynomial.X : Polynomial ℤ) ^ (k * n)).natDegree ≤ k * (N - 1) := by
    intro k
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro n hn
    refine (Polynomial.natDegree_C_mul_X_pow_le (if P n then (1 : ℤ) else 0) (k * n)).trans ?_
    exact Nat.mul_le_mul_left k (Finset.mem_Icc.mp hn).2
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  have hk' : k ≤ N - 1 := by
    rw [Finset.mem_range] at hk
    omega
  calc
    ((∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
      (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).natDegree
        ≤ 2 * (∑ n ∈ s, Polynomial.C (if P n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n)).natDegree :=
          Polynomial.natDegree_pow_le
    _ ≤ 2 * (k * (N - 1)) := Nat.mul_le_mul_left 2 (hinner k)
    _ ≤ 2 * ((N - 1) * (N - 1)) := by
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (N - 1) hk')
    _ = 2 * (N - 1) ^ 2 := by ring
