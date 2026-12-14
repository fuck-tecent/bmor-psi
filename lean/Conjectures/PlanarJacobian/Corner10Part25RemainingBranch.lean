import Conjectures.PlanarJacobian.Corner10Part25RemainingBranch.Descent

theorem Conjectures.PlanarJacobian.Corner10Part25RemainingBranch : (by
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
    let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
      Finsupp.single 0 e.1 + Finsupp.single 1 e.2
    let wt : (Fin 2 → ℤ) → (Fin 2 →₀ ℕ) → ℤ := fun w e =>
      w 0 * (e 0 : ℤ) + w 1 * (e 1 : ℤ)
    let edge : A → (Fin 2 → ℤ) → ℤ → (ℕ × ℕ) → (ℕ × ℕ) → Prop :=
      fun P w d a b =>
        eOf a ∈ P.support ∧ eOf b ∈ P.support ∧
        wt w (eOf a) = d ∧ wt w (eOf b) = d ∧
        ∀ e ∈ P.support, wt w e ≤ d ∧ (wt w e = d → a.2 ≤ e 1 ∧ e 1 ≤ b.2)
    ∀ (P Q : A) (m n : ℕ), 1 < m → 1 < n → Nat.Coprime m n →
      IsUnit (J P Q) → ¬ Inv ![P, Q] → P.totalDegree * n = Q.totalDegree * m →
      MvPolynomial.weightedTotalDegree ![1, 0] P * n =
        MvPolynomial.weightedTotalDegree ![1, 0] Q * m →
      (∀ e ∈ P.support, e 0 = MvPolynomial.weightedTotalDegree ![1, 0] P → e 0 < e 1) →
      edge P ![4, -1] (15 * (m : ℤ)) (4*m, m) (10*m, 25*m) →
      edge Q ![4, -1] (15 * (n : ℤ)) (4*n, n) (10*n, 25*n) → False) := by
  classical
  intro k _ _ _
  dsimp only
  intro P Q m n hm hn cop jac _ _ _ _ p q
  by_cases big : 3 ≤ m
  · exact Corner1025Step.exclude_start big hn cop (Corner1025Step.frozen_state P Q m n hm hn cop p q jac)
  · have h2 : m=2 := by omega
    have bigN : 3≤n := by
      by_contra! h
      have he : n=2 := by omega
      rw [h2,he] at cop
      exact (by decide : ¬ Nat.Coprime 2 2) cop
    have js : Corner1025Chart.J Q P = -Corner1025Chart.J P Q := by
      unfold Corner1025Chart.J
      ring
    have invert : IsUnit (Corner1025Chart.J Q P) := by rw [js]; exact jac.neg
    exact Corner1025Step.exclude_start bigN hm cop.symm
      (Corner1025Step.frozen_state Q P n m hn hm cop.symm q p invert)
