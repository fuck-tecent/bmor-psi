import Mathlib

theorem Conjectures.PlanarJacobian.QuadraticCollisionCertificate : (by
  classical
  exact
    let D : ℕ := 2
    let E := {e : Fin (D + 1) × Fin (D + 1) //
      2 ≤ e.1.val + e.2.val ∧ e.1.val + e.2.val ≤ D}
    let R := MvPolynomial (Fin 2 × E) ℚ
    let A := MvPolynomial (Fin 2) R
    let F : Fin 2 → A := fun i => MvPolynomial.X i +
      Finset.univ.sum (fun e : E =>
        MvPolynomial.C (MvPolynomial.X (i, e) : R) *
          MvPolynomial.X (0 : Fin 2) ^ e.val.1.val * MvPolynomial.X (1 : Fin 2) ^ e.val.2.val)
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let I : Ideal R := Ideal.span (
      ({MvPolynomial.eval (![1, 0] : Fin 2 → R) (F 0),
        MvPolynomial.eval (![1, 0] : Fin 2 → R) (F 1)} : Set R) ∪
      Set.range (fun a : Fin 2 →₀ ℕ => (J (F 0) (F 1) - 1).coeff a))
    (1 : R) ∈ I) := by
  classical
  intro D E R A F J I
  let h : R := MvPolynomial.C (1 / 2 : ℚ)
  have hhalf : h + h = 1 := by
    change MvPolynomial.C (1 / 2 : ℚ) + MvPolynomial.C (1 / 2 : ℚ) = 1
    rw [← map_add]
    norm_num
  let mid : Fin 2 → R := ![h, 0]
  let endpoint : Fin 2 → R := ![1, 0]
  -- For quadratic monomials the midpoint derivative equals the change along the axis.
  have term (c : R) (u v : ℕ) (huv : u + v = 2) :
      MvPolynomial.eval mid (MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2)^u * MvPolynomial.X (1 : Fin 2)^v)) =
      MvPolynomial.eval endpoint
        (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2)^u * MvPolynomial.X (1 : Fin 2)^v) := by
    rcases (show u = 0 ∧ v = 2 ∨ u = 1 ∧ v = 1 ∨ u = 2 ∧ v = 0 by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [mid, endpoint, pow_two, MvPolynomial.pderiv_X]
    linear_combination c * hhalf
  have slope (i : Fin 2) :
      MvPolynomial.eval mid (MvPolynomial.pderiv 0 (F i)) =
      MvPolynomial.eval endpoint (F i) := by
    dsimp only [F]
    simp only [map_add, map_sum]
    apply congrArg₂ (· + ·)
    · fin_cases i <;> simp [endpoint, MvPolynomial.pderiv_X]
    · apply Finset.sum_congr rfl
      intro e _
      exact term _ _ _ (by have he := e.property; change 2 ≤ _ ∧ _ ≤ 2 at he; omega)
  have hit (i : Fin 2) : MvPolynomial.eval endpoint (F i) ∈ I := by
    apply Ideal.subset_span
    apply Or.inl
    fin_cases i <;> simp [endpoint]
  have jac : MvPolynomial.eval mid (J (F 0) (F 1)) ∈ I := by
    simp only [J, map_sub, map_mul, slope]
    exact I.sub_mem (I.mul_mem_right _ (hit 0)) (I.mul_mem_left _ (hit 1))
  -- Evaluating the Jacobian error gives a linear combination of its coefficients.
  let err : A := J (F 0) (F 1) - 1
  have residual : MvPolynomial.eval mid err ∈ I := by
    rw [MvPolynomial.eval_eq]
    apply I.sum_mem
    intro d _
    exact I.mul_mem_right _ (Ideal.subset_span (Or.inr ⟨d, rfl⟩))
  have diff := I.sub_mem jac residual
  simpa [err] using diff
