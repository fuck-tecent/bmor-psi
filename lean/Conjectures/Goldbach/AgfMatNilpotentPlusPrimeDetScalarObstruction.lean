import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AgfMatNilpotentPlusPrimeDetScalarObstruction : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n → ∀ (c : ℤ),
    ¬ ∃ N X : Matrix (Fin n) (Fin n) ℤ,
      N ^ n = 0 ∧ X.det.natAbs.Prime ∧
      N + X = c • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  rintro n hn c ⟨N,X,hz,hp,he⟩
  have hnil : IsNilpotent N := ⟨n,hz⟩
  have hpoly : N.charpoly = Polynomial.X ^ n := by
    rw [← sub_eq_zero]
    apply IsNilpotent.eq_zero
    simpa only [Fintype.card_fin] using Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  have hh := Matrix.eval_charpoly N c
  rw [hpoly,Polynomial.eval_pow,Polynomial.eval_X,Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal,← he,add_sub_cancel_left] at hh
  rw [← hh,Int.natAbs_pow] at hp
  exact Nat.Prime.not_prime_pow hn hp
