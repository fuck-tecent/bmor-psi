import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

theorem Conjectures.TwinPrimes.Edge168Jac7Part15 : (by
  classical
  exact
    |Matrix.det (!![-1, 1, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, -1, 1, 0; 0, 0, -1, -1, -1, -1, 0; 1, 1, 1, 1, 1, 1, 1] : Matrix (Fin 7) (Fin 7) ℤ)| = 4) := by
  let A := (!![-1, 1, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, -1, 1, 0; 0, 0, -1, -1, -1, -1, 0; 1, 1, 1, 1, 1, 1, 1] : Matrix (Fin 7) (Fin 7) ℤ)
  let U : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => if i = j ∨ i < j ∧ j.val + 1 < 7 then 1 else 0
  have hu : U.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [U, (ne_of_lt hij).symm, not_lt.mpr hij.le]
  have h1 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [U]
  have hm : ∀ i j : Fin 7, i < j → (A * U) i j = 0 := by decide +kernel
  have hl : (A * U).IsLowerTriangular := fun i j hij => hm i j hij
  change |A.det| = _
  rw [← mul_one A.det, ← h1, ← Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hl]
  decide +kernel
