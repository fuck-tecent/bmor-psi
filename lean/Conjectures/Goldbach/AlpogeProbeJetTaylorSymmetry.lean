import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetTaylorSymmetry : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ (P : Polynomial ℚ) (k : ℕ) (a : ℚ), P.comp r = P →
      ((Polynomial.derivative^[k]) P).eval (N-a) = (-1:ℚ)^k * ((Polynomial.derivative^[k]) P).eval a) := by
  intro N X r U P k a hP
  have hr_deriv : Polynomial.derivative r = Polynomial.C (-1 : ℚ) := by
    dsimp [r, X]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, map_neg, map_one]
  have hiter : ∀ m : ℕ, (Polynomial.derivative^[m]) (P.comp r) =
      Polynomial.C ((-1 : ℚ) ^ m) * ((Polynomial.derivative^[m]) P).comp r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
          Polynomial.derivative_comp, hr_deriv, Function.iterate_succ_apply']
      rw [pow_succ, map_mul]
      ring
  have hkey := hiter k
  rw [hP] at hkey
  have hev := congrArg (fun F : Polynomial ℚ => F.eval a) hkey
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp] at hev
  have hr_eval : r.eval a = N - a := by
    dsimp [r, X]; simp
  rw [hr_eval] at hev
  have h1 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc ((Polynomial.derivative^[k]) P).eval (N - a)
      = 1 * ((Polynomial.derivative^[k]) P).eval (N - a) := (one_mul _).symm
    _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * ((Polynomial.derivative^[k]) P).eval (N - a)) := by
          rw [← mul_assoc, h1]
    _ = (-1 : ℚ) ^ k * ((Polynomial.derivative^[k]) P).eval a := by rw [← hev]
