import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetLogPole : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ a b : ℕ,
      let V := X^a*r^b
      U * Polynomial.derivative V = (Polynomial.C (a:ℚ)*r - Polynomial.C (b:ℚ)*X)*V) := by
  intro N X r U a b V
  simp only [X, r, U, V]
  rcases Nat.eq_zero_or_eq_succ_pred a with ha | ha <;>
  rcases Nat.eq_zero_or_eq_succ_pred b with hb | hb
  · subst ha; subst hb; simp
  · subst ha; rw [hb]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring
  · subst hb; rw [ha]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring
  · rw [ha, hb]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring
