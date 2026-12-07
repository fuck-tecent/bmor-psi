import Mathlib

theorem Conjectures.Goldbach.QuadraticIrreducibleDiscriminant : (by
    classical
    exact ∀ (K : Type) [Field K] [CharZero K] (a b : K),
      Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) ↔
        ¬ IsSquare (a ^ 2 - 4 * b)) := by
  classical
  intro K _ _ a b
  let f : Polynomial K := Polynomial.X^2+Polynomial.C a*Polynomial.X+Polynomial.C b
  have hdeg : f.natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    simpa [f] using
      (Polynomial.degree_quadratic (a:= (1:K)) (b:=a) (c:=b) one_ne_zero)
  have hf0 : f ≠ 0 := by intro h; simp [h] at hdeg
  change Irreducible f ↔ ¬ IsSquare (a ^ 2 - 4 * b)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Polynomial.roots_eq_zero_iff_not_isRoot hf0]
  constructor
  · intro h hs
    rcases hs with ⟨s,hs⟩
    have hds : discrim (1:K) a b = s*s := by simpa [discrim] using hs
    obtain ⟨x,hx⟩ := exists_quadratic_eq_zero (a:=(1:K)) one_ne_zero ⟨s,hds⟩
    exact h x (by simpa [f, Polynomial.IsRoot, pow_two] using hx)
  · intro h x hx
    have he : (1:K)*(x*x)+a*x+b=0 := by simpa [f, Polynomial.IsRoot, pow_two] using hx
    have hds := discrim_eq_sq_of_quadratic_eq_zero he
    apply h
    refine ⟨2*x+a, ?_⟩
    simpa [discrim, pow_two] using hds
