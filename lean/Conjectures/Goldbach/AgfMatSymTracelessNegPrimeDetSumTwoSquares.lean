import Mathlib

theorem Conjectures.Goldbach.AgfMatSymTracelessNegPrimeDetSumTwoSquares : (by
  classical
  exact
    (∀ X : Matrix (Fin 2) (Fin 2) ℤ, X.transpose = X → Matrix.trace X = 0 → X.det ≤ 0) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℤ, X.transpose = X → Matrix.trace X = 0 →
      (-X.det).natAbs.Prime → (-X.det) % 4 ≠ 3)) := by
  have form (X : Matrix (Fin 2) (Fin 2) ℤ) (hs : X.transpose = X)
      (ht : Matrix.trace X = 0) :
      -X.det = (X 0 0)^2 + (X 0 1)^2 := by
    have hsym : X 1 0 = X 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hs
    have htr : X 0 0 + X 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using ht
    have hh : X 1 1 = -X 0 0 := by omega
    rw [Matrix.det_fin_two, hsym, hh]
    ring
  have square (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] <;> decide
  constructor
  · intro X hs ht
    have h := form X hs ht
    nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 0 1)]
  · intro X hs ht _
    rw [form X hs ht, Int.add_emod]
    have h := square (X 0 0)
    have g := square (X 0 1)
    omega
