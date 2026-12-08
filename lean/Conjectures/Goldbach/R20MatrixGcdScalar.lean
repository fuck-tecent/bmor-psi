import Mathlib

theorem Conjectures.Goldbach.R20MatrixGcdScalar : (by
    classical
    exact ∀ (n : ℕ) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ),
      (Finset.univ.gcd (fun x : Fin n × Fin n => (c • A) x.1 x.2)) =
      (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) * c.natAbs) := by
  intro n c A
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.gcd_mul_left, ← Int.abs_eq_normalize, Int.natCast_natAbs, mul_comm]
