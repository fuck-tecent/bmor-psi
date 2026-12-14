import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetCriticalContact : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ k : ℕ,
      ((Polynomial.derivative^[2*k]) ((U - Polynomial.C (N^2/4))^k)).eval (N/2) =
        (-1:ℚ)^k * ((2*k).factorial:ℚ)) := by
  intro N X r U k
  have hU_sub : U - Polynomial.C (N ^ 2 / 4) = Polynomial.C (-1 : ℚ) * (X - Polynomial.C (N / 2)) ^ 2 := by
    dsimp [U, r, X]
    have h1 : Polynomial.C (N ^ 2 / 4 : ℚ) = Polynomial.C (N / 2) * Polynomial.C (N / 2) := by
      rw [← map_mul]; congr 1; ring
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h1, h2, map_neg, map_one]; ring
  have hpow : (U - Polynomial.C (N ^ 2 / 4)) ^ k =
      Polynomial.C ((-1 : ℚ) ^ k) * (X - Polynomial.C (N / 2)) ^ (2 * k) := by
    rw [hU_sub, mul_pow, ← map_pow, ← pow_mul]
  have hderiv_C : ∀ (m : ℕ) (c : ℚ) (f : Polynomial ℚ),
      (Polynomial.derivative^[m]) (Polynomial.C c * f) = Polynomial.C c * (Polynomial.derivative^[m]) f := by
    intro m c f
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          Polynomial.derivative_C_mul]
  have hderiv_pow : ∀ (m : ℕ) (a : ℚ),
      (Polynomial.derivative^[m]) ((X - Polynomial.C a) ^ m) = Polynomial.C (m.factorial : ℚ) := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have hd : Polynomial.derivative ((X - Polynomial.C a) ^ (m + 1)) =
          Polynomial.C ((m + 1 : ℕ) : ℚ) * (X - Polynomial.C a) ^ m := by
        dsimp [X]
        rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
      rw [hd, hderiv_C, ih, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      ring
  rw [hpow, hderiv_C, hderiv_pow, ← map_mul, Polynomial.eval_C]
