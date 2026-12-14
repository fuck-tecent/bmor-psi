import Conjectures.PlanarJacobian.DegreeWindowClassification.Main

theorem Conjectures.PlanarJacobian.DegreeWindowClassification : (by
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
    ∀ P Q : A, IsUnit (J P Q) → max P.totalDegree Q.totalDegree < 125 → ¬ Inv ![P, Q] →
      (P.totalDegree, Q.totalDegree) = (72, 108) ∨
      (P.totalDegree, Q.totalDegree) = (108, 72)) := by
  classical
  intro k _ _ _ A X J Inv P Q hJ hmax hbad
  exact (WindowClass.no_counterexample_below_125 P Q hJ hmax hbad).elim
