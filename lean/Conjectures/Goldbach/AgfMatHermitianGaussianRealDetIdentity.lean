import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

theorem Conjectures.Goldbach.AgfMatHermitianGaussianRealDetIdentity : (by
  classical
  exact ∀ (a d : ℤ) (z : GaussianInt),
    let H : Matrix (Fin 2) (Fin 2) GaussianInt :=
      Matrix.of ![![(a : GaussianInt), z], ![star z, (d : GaussianInt)]]
    H.det = ((a * d - z.norm : ℤ) : GaussianInt)) := by
  intro a d z
  dsimp only
  rw [Matrix.det_fin_two_of, Int.cast_sub, Int.cast_mul, Zsqrtd.norm_eq_mul_conj]
