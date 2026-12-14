import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetDoubleCenter : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ P : Polynomial ℚ, P ≠ 0 →
      (P.comp U).rootMultiplicity (N/2) = 2 * P.rootMultiplicity (N^2/4)) := by
  intro N X r U P hP
  set c : ℚ := N ^ 2 / 4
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
  have hU_sub : U - Polynomial.C c = -((X - Polynomial.C (N / 2)) ^ 2) := by
    dsimp [U, r, X, c]
    have h1 : Polynomial.C (N ^ 2 / 4 : ℚ) = Polynomial.C (N / 2) * Polynomial.C (N / 2) := by
      rw [← map_mul]; congr 1; ring
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h1, h2]
    ring
  have hcomp : P.comp U = (X - Polynomial.C (N / 2)) ^ (2 * k) * ((-1 : Polynomial ℚ) ^ k * Q.comp U) := by
    conv_lhs => rw [hPQ]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, hU_sub]
    have hneg : -((X - Polynomial.C (N / 2)) ^ 2) = (X - Polynomial.C (N / 2)) ^ 2 * (-1 : Polynomial ℚ) := by ring
    rw [hneg, mul_pow, ← pow_mul, mul_assoc]
  set R : Polynomial ℚ := (-1 : Polynomial ℚ) ^ k * Q.comp U
  have hR_eval : R.eval (N / 2) ≠ 0 := by
    dsimp [R, U, r, X]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    have heq : N / 2 * (N - N / 2) = c := by dsimp [c]; ring
    rw [heq]
    exact hQ_eval
  have hR0 : R ≠ 0 := fun h0 => hR_eval (by simp [h0])
  have hR_mult : R.rootMultiplicity (N / 2) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot => absurd hroot hR_eval
  have hprod0 : (X - Polynomial.C (N / 2)) ^ (2 * k) * R ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) hR0
  rw [hcomp, Polynomial.rootMultiplicity_mul hprod0, Polynomial.rootMultiplicity_X_sub_C_pow,
      hR_mult, add_zero]
