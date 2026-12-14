import Mathlib

theorem Conjectures.Goldbach.Anon15GramRight : (by
  classical
  exact
    ∀ a b c d : ℤ,
    let B : Matrix (Fin 4) (Fin 4) ℤ := !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a]
    B * B.transpose = (a^2+b^2+c^2+d^2) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
  intro a b c d B
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
