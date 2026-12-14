import Mathlib

theorem Conjectures.PlanarJacobian.MinimalDegreePair : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Bad : A → A → Prop := fun P Q => IsUnit (J P Q) ∧ ¬ Inv ![P, Q]
    (∀ P Q : A, P.totalDegree ≤ 2 → IsUnit (J P Q) → Inv ![P, Q]) →
    (∀ P Q : A, Bad P Q → P.totalDegree ≤ Q.totalDegree →
      2 < P.totalDegree + Q.totalDegree → P.totalDegree ∣ Q.totalDegree →
      ∃ Q' : A, Bad P Q' ∧ Q'.totalDegree < Q.totalDegree) →
    (∃ P Q : A, Bad P Q) →
    ∃ P Q : A, Bad P Q ∧ 3 ≤ P.totalDegree ∧ P.totalDegree < Q.totalDegree ∧
      ¬ P.totalDegree ∣ Q.totalDegree ∧
      (∀ U V : A, Bad U V → P.totalDegree + Q.totalDegree ≤ U.totalDegree + V.totalDegree)) := by
  classical
  intro k _ _ A X J Inv Bad quad lower existsBad
  have swapBad (P Q : A) (b : Bad P Q) : Bad Q P := by
    have hj : J Q P = -J P Q := by dsimp [J]; ring
    refine ⟨(by rw [hj]; exact b.1.neg), ?_⟩
    rintro ⟨G, left, right⟩
    apply b.2
    let S : Fin 2 → A := ![X 1, X 0]
    let H : Fin 2 → A := fun i => MvPolynomial.bind₁ S (G i)
    have hs : (fun i => MvPolynomial.bind₁ (![P,Q] : Fin 2 → A) (S i)) = ![Q,P] := by
      funext i; fin_cases i <;> simp [S, X]
    refine ⟨H, ?_, ?_⟩
    · funext i
      change MvPolynomial.bind₁ _ (MvPolynomial.bind₁ S (G i)) = X i
      rw [MvPolynomial.bind₁_bind₁, hs]
      exact congrFun left i
    · have h0 : MvPolynomial.bind₁ G Q = X 0 := congrFun right 0
      have h1 : MvPolynomial.bind₁ G P = X 1 := congrFun right 1
      funext i
      fin_cases i
      · change MvPolynomial.bind₁ (fun j => MvPolynomial.bind₁ S (G j)) P = X 0
        rw [← MvPolynomial.bind₁_bind₁, h1]
        simp [X, S]
      · change MvPolynomial.bind₁ (fun j => MvPolynomial.bind₁ S (G j)) Q = X 1
        rw [← MvPolynomial.bind₁_bind₁, h0]
        simp [X, S]
  let pred : ℕ → Prop := fun n => ∃ P Q : A, Bad P Q ∧ P.totalDegree + Q.totalDegree = n
  obtain ⟨U,V,b⟩ := existsBad
  have ex : ∃ n, pred n := ⟨_, U, V, b, rfl⟩
  obtain ⟨P,Q,b,hmin⟩ := Nat.find_spec ex
  have ord : ∃ P Q : A, Bad P Q ∧ P.totalDegree ≤ Q.totalDegree ∧
      P.totalDegree + Q.totalDegree = Nat.find ex := by
    by_cases h : P.totalDegree ≤ Q.totalDegree
    · exact ⟨P,Q,b,h,hmin⟩
    · exact ⟨Q,P,swapBad P Q b,by omega, by omega⟩
  obtain ⟨P,Q,b,hpq,hs⟩ := ord
  have hm (U V : A) (b' : Bad U V) : P.totalDegree + Q.totalDegree ≤ U.totalDegree + V.totalDegree := by
    rw [hs]
    exact Nat.find_min' ex (show pred _ from ⟨U,V,b',rfl⟩)
  have hp : 3 ≤ P.totalDegree := by
    by_contra! h
    exact b.2 (quad P Q (by omega) b.1)
  have nd : ¬ P.totalDegree ∣ Q.totalDegree := by
    intro hd
    obtain ⟨T,bt,ht⟩ := lower P Q b hpq (by omega) hd
    have := hm P T bt
    omega
  have ne : P.totalDegree ≠ Q.totalDegree := fun e => nd (e ▸ dvd_refl _)
  exact ⟨P,Q,b,hp,by omega,nd,hm⟩
