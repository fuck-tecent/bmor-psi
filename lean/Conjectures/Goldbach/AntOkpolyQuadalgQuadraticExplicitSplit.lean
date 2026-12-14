import Mathlib

theorem Conjectures.Goldbach.AntOkpolyQuadalgQuadraticExplicitSplit : (by
  classical
  exact ∀ (a : ℤ) (c : QuadraticAlgebra ℤ a 1),
    IsDomain (QuadraticAlgebra ℤ a 1) →
    ¬ IsSquare (1 - 4 * c) →
    ∃ g h : Polynomial (QuadraticAlgebra ℤ a 1),
      g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Polynomial.X ^ 2 + Polynomial.C c = g + h) := by
  intro a c hdom hsq
  have := hdom
  have hdeg : (Polynomial.X - Polynomial.C c : Polynomial (QuadraticAlgebra ℤ a 1)).degree
      < ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X_sub_C]; norm_num
  have hg : (Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c) :
      Polynomial (QuadraticAlgebra ℤ a 1)).Monic := Polynomial.monic_X_pow_sub hdeg
  have hnd : (Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c) :
      Polynomial (QuadraticAlgebra ℤ a 1)).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  refine ⟨Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c), Polynomial.X, hg,
    Polynomial.monic_X, ?_, Polynomial.irreducible_X, by ring⟩
  rw [hg.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hnd]) (by rw [hnd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [Polynomial.mem_roots hg.ne_zero, Polynomial.IsRoot.def] at hx
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  exact hsq ⟨2 * x - 1, by linear_combination (-4 : QuadraticAlgebra ℤ a 1) * hx⟩
