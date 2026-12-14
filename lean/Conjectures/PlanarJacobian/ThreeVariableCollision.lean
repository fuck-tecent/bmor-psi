import Mathlib

theorem Conjectures.PlanarJacobian.ThreeVariableCollision : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let A3 := MvPolynomial (Fin 3) k
    let X3 : Fin 3 → A3 := MvPolynomial.X
    let x := X3 0
    let y := X3 1
    let z := X3 2
    let h := 1 + 2 * x * y
    let G : Fin 3 → A3 := ![
      h ^ 3 * z + 4 * y ^ 2 * h * (2 + 3 * x * y),
      y + 3 * x * h ^ 2 * z + 12 * x * y ^ 2 * (2 + 3 * x * y),
      -x + 3 * x ^ 2 * y + x ^ 3 * z]
    Matrix.det (Matrix.of (fun i j : Fin 3 => MvPolynomial.pderiv j (G i))) = 1 ∧
    (fun i => MvPolynomial.eval (![1, 0, 1] : Fin 3 → k) (G i)) = ![1, 3, 0] ∧
    (fun i => MvPolynomial.eval (![0, 3, -71] : Fin 3 → k) (G i)) = ![1, 3, 0]) := by
  classical
  intro k _ _
  have pderivOfNat (j : Fin 3) (n : ℕ) [n.AtLeastTwo] :
      MvPolynomial.pderiv j (ofNat(n) : MvPolynomial (Fin 3) k) = 0 :=
    (MvPolynomial.pderiv j).map_natCast n
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [MvPolynomial.pderiv_X, pderivOfNat]
    ring
  all_goals
    funext i
    fin_cases i <;> norm_num
