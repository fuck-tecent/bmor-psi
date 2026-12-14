import Mathlib

theorem Conjectures.Goldbach.AgfMatAnyDimGlnPlusPrimeZeroObstruction : (by
  classical
  exact ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ),
    ¬ ∃ U X : Matrix (Fin n) (Fin n) R,
      IsUnit U.det ∧ Prime X.det ∧ U + X = 0) := by
  classical
  intro R hComm hDom n h
  obtain ⟨U, X, hU, hX, hUX⟩ := h
  have hXneg : X = -U := by
    have h1 := congrArg (fun M => -U + M) hUX
    simpa using h1
  have hdet : X.det = (-1 : R) ^ n * U.det := by
    rw [hXneg, Matrix.det_neg, Fintype.card_fin]
  have hneg1 : IsUnit (-1 : R) := isUnit_one.neg
  have hpow : IsUnit ((-1 : R) ^ n) := hneg1.pow n
  have hunit : IsUnit X.det := by
    rw [hdet]
    exact IsUnit.mul hpow hU
  exact hX.not_isUnit hunit
