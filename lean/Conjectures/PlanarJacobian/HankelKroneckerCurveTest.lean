import Mathlib
import Conjectures.PlanarJacobian.HankelGridNonvanishing
import Conjectures.PlanarJacobian.BlueHamiltonianHankelCriterion

private def curveCode (B : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0 + (B+1)*e 1

private noncomputable def curvePolynomial {k : Type*} [Field k] (B : ℕ) (P : MvPolynomial (Fin 2) k) :
    Polynomial k := ∑ e ∈ P.support, Polynomial.monomial (curveCode B e) (P.coeff e)

private theorem curve_eval {k : Type*} [Field k] (B : ℕ)
    (P : MvPolynomial (Fin 2) k) (t : k) :
    (curvePolynomial B P).eval t = MvPolynomial.eval ![t,t^(B+1)] P := by
  classical
  simp only [curvePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    MvPolynomial.eval_eq', Fin.prod_univ_two]
  apply Finset.sum_congr rfl
  intro e he
  simp only [curveCode, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_add, pow_mul]

private theorem exponent_bound {k : Type*} [Field k] {B : ℕ}
    {P : MvPolynomial (Fin 2) k} (hd : P.totalDegree ≤ B)
    {e : Fin 2 →₀ ℕ} (he : e ∈ P.support) : e 0+e 1 ≤ B := by
  have h := (MvPolynomial.le_totalDegree he).trans hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

private theorem curve_code_inj {B : ℕ} {e f : Fin 2 →₀ ℕ}
    (he : e 0+e 1 ≤ B) (hf : f 0+f 1 ≤ B)
    (hc : curveCode B e = curveCode B f) : e = f := by
  have h1 : e 1 = f 1 := by
    apply Nat.le_antisymm
    · by_contra hnot
      have hlt : f 1+1 ≤ e 1 := by omega
      have hmul := Nat.mul_le_mul_left (B+1) hlt
      dsimp [curveCode] at hc
      nlinarith
    · by_contra hnot
      have hlt : e 1+1 ≤ f 1 := by omega
      have hmul := Nat.mul_le_mul_left (B+1) hlt
      dsimp [curveCode] at hc
      nlinarith
  have h0 : e 0 = f 0 := by
    dsimp [curveCode] at hc
    rw [h1] at hc
    omega
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem curve_degree {k : Type*} [Field k] {B : ℕ}
    {P : MvPolynomial (Fin 2) k} (hd : P.totalDegree ≤ B) :
    (curvePolynomial B P).natDegree ≤ B*(B+1) := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  have h := exponent_bound hd he
  have hmul := Nat.mul_le_mul_left (B+1) h
  dsimp [curveCode]
  nlinarith

private theorem curve_coeff {k : Type*} [Field k] {B : ℕ}
    {P : MvPolynomial (Fin 2) k} (hd : P.totalDegree ≤ B)
    {e : Fin 2 →₀ ℕ} (he : e ∈ P.support) :
    (curvePolynomial B P).coeff (curveCode B e) = P.coeff e := by
  classical
  simp only [curvePolynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem e he]
  · simp
  · intro f hf hfe
    have hcode : curveCode B f ≠ curveCode B e := by
      intro hcode
      exact hfe (curve_code_inj (exponent_bound hd hf) (exponent_bound hd he) hcode)
    simp [Polynomial.coeff_monomial, hcode]

private theorem curve_zero {k : Type*} [Field k] {B : ℕ}
    {P : MvPolynomial (Fin 2) k} (hd : P.totalDegree ≤ B) (S : Finset k)
    (hs : B*(B+1) < S.card) (hz : ∀ t ∈ S, MvPolynomial.eval ![t,t^(B+1)] P = 0) :
    P = 0 := by
  classical
  have hcurve : curvePolynomial B P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
      (fun t ht => (curve_eval B P t).trans (hz t ht)) ((curve_degree hd).trans_lt hs)
  by_contra hP
  have hnonempty : P.support.Nonempty := by simpa using hP
  obtain ⟨e,he⟩ := hnonempty
  have hc := congrArg (fun Q : Polynomial k => Q.coeff (curveCode B e)) hcurve
  rw [curve_coeff hd he] at hc
  exact (MvPolynomial.mem_support_iff.mp he) (by simpa using hc)

theorem Conjectures.PlanarJacobian.HankelKroneckerCurveTest : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P Q : A, J P Q = 1 →
    let m := P.totalDegree
    3 ≤ m → P.degreeOf 1 = m →
    let D : A → A := J P
    let W : Matrix (Fin (m+1)) (Fin (m+1)) A :=
      fun i j => (D^[i.val+j.val+1]) (X 0)
    let B := (m+1) + (m+1)^2*(m-2)
    ∀ S : Finset k, B*(B+1) < S.card →
      ((∀ t ∈ S, MvPolynomial.eval ![t,t^(B+1)] W.det = 0) ↔
      (∃ R T : A,
        MvPolynomial.bind₁ ![P,Q] R = X 0 ∧ MvPolynomial.bind₁ ![P,Q] T = X 1 ∧
        MvPolynomial.bind₁ ![R,T] P = X 0 ∧ MvPolynomial.bind₁ ![R,T] Q = X 1))) := by
  classical
  intro k _ _ A X J P Q hJ m hm hdeg D W B S hS
  have hu : IsUnit (J P Q) := by rw [hJ]; exact isUnit_one
  have hd : W.det.totalDegree ≤ B :=
    (Conjectures.PlanarJacobian.HankelGridNonvanishing k P hm).1
  have hcriterion :
      (∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ ![P,Q] (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (![P,Q] i)) = X) ↔ W.det = 0 := by
    have hc := Conjectures.PlanarJacobian.BlueHamiltonianHankelCriterion k P Q hu
    dsimp only at hc
    rw [hdeg] at hc
    exact hc
  constructor
  · intro hz
    have hdet : W.det = 0 := curve_zero hd S hS hz
    obtain ⟨G,hleft,hright⟩ := hcriterion.mpr hdet
    have hG : ![G 0,G 1] = G := by
      funext i
      fin_cases i <;> rfl
    refine ⟨G 0,G 1,congrFun hleft 0,congrFun hleft 1,?_,?_⟩
    · simpa only [hG, Matrix.cons_val_zero] using congrFun hright 0
    · simpa only [hG, Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun hright 1
  · rintro ⟨R,T,hR,hT,hP,hQ⟩
    have hInv : ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ ![P,Q] (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (![P,Q] i)) = X := by
      refine ⟨![R,T],?_,?_⟩
      · funext i
        fin_cases i
        · exact hR
        · exact hT
      · funext i
        fin_cases i
        · exact hP
        · exact hQ
    have hdet := hcriterion.mp hInv
    intro t ht
    rw [hdet]
    simp

