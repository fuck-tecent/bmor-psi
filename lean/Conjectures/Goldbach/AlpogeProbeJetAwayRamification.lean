import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetAwayRamification : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ (a : ℚ) (P : Polynomial ℚ), 2*a ≠ N → P ≠ 0 →
      (P.comp U).rootMultiplicity a = P.rootMultiplicity (a*(N-a))) := by
  intro N X r U a P h2a hP
  set c : ℚ := a * (N - a)
  set k : ℕ := P.rootMultiplicity c
  obtain ⟨Q, hPQ⟩ := Polynomial.pow_rootMultiplicity_dvd P c
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ; exact hP hPQ
  have hQ_mult : Q.rootMultiplicity c = 0 := by
    have hmul := Polynomial.rootMultiplicity_mul (x := c) (p := (X - Polynomial.C c) ^ k) (q := Q) (by rw [← hPQ]; exact hP)
    rw [← hPQ, Polynomial.rootMultiplicity_X_sub_C_pow] at hmul
    omega
  have hQ_eval : Q.eval c ≠ 0 := fun hroot =>
    hQ0 ((Polynomial.rootMultiplicity_eq_zero_iff (p := Q) (x := c)).mp hQ_mult hroot)
  have hU_sub : U - Polynomial.C c = -(X - Polynomial.C a) * (X - Polynomial.C (N - a)) := by
    dsimp [U, r, X, c]
    rw [map_mul, map_sub]
    ring
  have hcomp : P.comp U = (X - Polynomial.C a) ^ k * ((-(X - Polynomial.C (N - a))) ^ k * Q.comp U) := by
    conv_lhs => rw [hPQ]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, hU_sub]
    have hneg : (-(X - Polynomial.C a) * (X - Polynomial.C (N - a))) =
        (X - Polynomial.C a) * (-(X - Polynomial.C (N - a))) := by ring
    rw [hneg, mul_pow, mul_assoc]
  set R : Polynomial ℚ := (-(X - Polynomial.C (N - a))) ^ k * Q.comp U
  have hR_eval : R.eval a ≠ 0 := by
    dsimp [R, U, r, X]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp]
    apply mul_ne_zero
    · apply pow_ne_zero
      intro h0
      apply h2a
      linarith
    · exact hQ_eval
  have hR0 : R ≠ 0 := fun h0 => hR_eval (by simp [h0])
  have hR_mult : R.rootMultiplicity a = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot => absurd hroot hR_eval
  have hprod0 : (X - Polynomial.C a) ^ k * R ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hR0
  rw [hcomp, Polynomial.rootMultiplicity_mul hprod0, Polynomial.rootMultiplicity_X_sub_C_pow,
      hR_mult, add_zero]
