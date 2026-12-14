import Mathlib

theorem Conjectures.Goldbach.PortCharTwoPolynomialFrobeniusSplit : (by
  classical
  exact
    ∀ F : Polynomial (ZMod 2),
      let even : Polynomial (ZMod 2) :=
        ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))
      let odd : Polynomial (ZMod 2) :=
        ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))
      F = even ^ 2 + Polynomial.X * odd ^ 2) := by
  -- Independent proof of CappuChira's MIT-licensed Part5 statement
  -- (fq-char2-full-chowla-collapse, 14025b636c5397ba9719350473e1b0e2361b17de).
  intro F
  let term := fun i => Polynomial.monomial i (F.coeff i)
  have pair (n : ℕ) :
      ∑ i ∈ Finset.range (2 * n), term i =
        (∑ i ∈ Finset.range n, term (2 * i)) +
        ∑ i ∈ Finset.range n, term (2 * i + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ac_rfl
  have square (f : ℕ → ZMod 2) :
      (∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (f i)) ^ 2 =
        ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial (2 * i) (f i) := by
    rw [← frobenius_def, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [frobenius_def, pow_two, Polynomial.monomial_mul_monomial, two_mul,
      (by decide : ∀ a : ZMod 2, a * a = a) (f i)]
  dsimp only
  rw [square (fun i => F.coeff (2 * i)), square (fun i => F.coeff (2 * i + 1)),
    Finset.mul_sum]
  simp only [Polynomial.X_mul_monomial]
  exact (F.as_sum_range' (2 * (F.natDegree + 1)) (by omega)).trans (pair _)
