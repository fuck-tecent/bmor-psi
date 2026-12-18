import Mathlib

theorem Conjectures.Millennium.HalfLinePolynomialExponential : (by
  classical
  exact
    ∀ c : ℝ, 0 < c → ∀ N : ℕ, MeasureTheory.IntegrableOn (fun t : ℝ => (1 + t) ^ N * Real.exp (-c * t)) (Set.Ioi 0)) := by
  intro c hc N
  -- Independent proof of the statement credited to OpenAI NavierStokesAndEuler,
  -- FlatPrimitiveFactor.polynomial_exp_integrable (f9e8bc5b), using Mathlib's
  -- Gaussian integral lemma and induction on the shifted polynomial degree.
  have aux (n a : ℕ) : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ a * (1 + t) ^ n * Real.exp (-c * t)) (Set.Ioi 0) := by
    induction n generalizing a with
    | zero =>
      simpa only [pow_zero, mul_one, Real.rpow_natCast, Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := (a : ℝ)) (p := 1)
          (by have := Nat.cast_nonneg (α := ℝ) a; linarith) zero_lt_one hc
    | succ n ih =>
      have eq : (fun t : ℝ => t ^ a * (1 + t) ^ (n+1) * Real.exp (-c * t)) =
          (fun t : ℝ => t ^ a * (1 + t) ^ n * Real.exp (-c * t)) +
          (fun t : ℝ => t ^ (a+1) * (1 + t) ^ n * Real.exp (-c * t)) := by
        funext t
        simp only [Pi.add_apply, pow_succ]
        ring
      rw [eq]
      exact (ih a).add (ih (a+1))
  simpa only [pow_zero, one_mul] using aux N 0
