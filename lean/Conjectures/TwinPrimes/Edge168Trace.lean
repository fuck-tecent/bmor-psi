import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

theorem Conjectures.TwinPrimes.Edge168Trace : (by
  classical
  exact
    ∀ (m n : ℕ) (L : Matrix (Fin m) (Fin n) ℂ),
    let G := L * L.conjTranspose
    Matrix.trace (G^3) = ∑ i, ∑ j, ∑ k, G i j * G j k * G k i) := by
  classical
  intro m n L G
  rw [pow_succ', sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
