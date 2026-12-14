import Conjectures.PlanarJacobian.DegreeWindowReduction.MarkChain

theorem Conjectures.PlanarJacobian.DegreeWindowReduction : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let hull : List (ℤ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
      convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ vertices})
    let N : A → Set (ℚ × ℚ) := fun P =>
      convexHull ℚ ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℚ), (e 1 : ℚ))) '' (P.support : Set _))
    ∀ U V : A, U.totalDegree = 72 → V.totalDegree = 108 →
      IsUnit (J U V) → ¬ Inv ![U, V] →
      ∃ P Q : A, J P Q = X 0 ^ 2 ∧
        ((N P = hull [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)] ∧ N Q = hull [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)]) ∨ (N P = hull [(0, 0), (1, 0), (8, 14), (8, 16)] ∧ N Q = hull [(0, 0), (2, 1), (12, 21), (12, 24)]))) := by
  intro k _ _ _
  dsimp only
  intro U V hu hv hj bad
  exact DegreeWindow.reduce_window (U := U) (V := V) hu hv hj bad
