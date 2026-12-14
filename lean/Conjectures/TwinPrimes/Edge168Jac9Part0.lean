import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

theorem Conjectures.TwinPrimes.Edge168Jac9Part0 : (by
  classical
  exact
    |Matrix.det (!![-1, 1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 1; 1, 1, 1, 1, 1, 1, 1, 1, 1] : Matrix (Fin 9) (Fin 9) ℤ)| = 9) := by
  let A := (!![-1, 1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 1; 1, 1, 1, 1, 1, 1, 1, 1, 1] : Matrix (Fin 9) (Fin 9) ℤ)
  let U : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j => if i ≤ j then 1 else 0
  have hu : U.IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  have h1 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [U]
  have hm : ∀ i j : Fin 9, i < j → (A * U) i j = 0 := by decide +kernel
  have hl : (A * U).IsLowerTriangular := fun i j hij => hm i j hij
  change |A.det| = _
  rw [← mul_one A.det, ← h1, ← Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hl]
  decide +kernel
