import Mathlib

theorem Conjectures.Goldbach.OaiDec12A04LogRadicalMul : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ {m n : ℕ} (h : m.Coprime n), Real.log (radical (m * n)) = Real.log (radical m) + Real.log (radical n)) := by
  intro radical m n h
  have hrad : radical (m * n) = radical m * radical n := by
    simp only [radical]
    rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)]
  have hpos : ∀ k : ℕ, radical k ≠ 0 := by
    intro k
    simp only [radical]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hrad, Nat.cast_mul, Real.log_mul (by exact_mod_cast hpos m) (by exact_mod_cast hpos n)]
