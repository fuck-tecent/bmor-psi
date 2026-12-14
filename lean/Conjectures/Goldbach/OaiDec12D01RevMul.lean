import Mathlib

theorem Conjectures.Goldbach.OaiDec12D01RevMul : (by
  classical
  exact
    ∀ {m n R : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [CommRing R], ∀ (A : Matrix n m R) (B : Matrix m n R), (A * B).charpolyRev = (B * A).charpolyRev) := by
  intro m n R _ _ _ _ _ A B
  rw [Matrix.charpolyRev, Matrix.charpolyRev, Matrix.map_mul, Matrix.map_mul,
    ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]
