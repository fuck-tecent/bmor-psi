import Conjectures.PlanarJacobian.WeightedLeadingBracket
import Conjectures.PlanarJacobian.QuadraticComponent
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

namespace PlanarDiagonal
open MvPolynomial Finsupp
private abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
private theorem wsum {w : Fin 2 → ℤ} {P : A k} {v : ℤ}
    (h : IsWeightedHomogeneous w P v) {e} (he : P.coeff e ≠ 0) :
    (e 0 : ℤ) * w 0 + (e 1 : ℤ) * w 1 = v := by
  simpa [weight_eq_sum, Fin.sum_univ_two, nsmul_eq_mul] using h he

private theorem euler {w : Fin 2 → ℤ} {P : A k} {v : ℤ}
    (h : IsWeightedHomogeneous w P v) :
    (w 0 : A k) * (X 0 * pderiv 0 P) + (w 1 : A k) * (X 1 * pderiv 1 P) = (v : A k) * P := by
  classical
  conv => enter [1,1,2,2,2]; rw [P.as_sum]
  conv => enter [1,2,2,2,2]; rw [P.as_sum]
  conv => enter [2,2]; rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, X_mul_pderiv_monomial, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hw := wsum h (MvPolynomial.mem_support_iff.mp he)
  have h' : (e 0 : A k) * (w 0 : A k) + (e 1 : A k) * (w 1 : A k) = (v : A k) := by
    exact_mod_cast hw
  linear_combination monomial e (P.coeff e) * h'

omit [CharZero k] in
private theorem topdata (P : A k) (hp : P ≠ 0) :
    ∃ e, P.coeff e ≠ 0 ∧ e.degree = P.totalDegree := by
  classical
  obtain ⟨e,he,hm⟩ := P.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
  exact ⟨e,MvPolynomial.mem_support_iff.mp he,hm.symm⟩

omit [CharZero k] in
private theorem top_weight {w : Fin 2 → ℤ} {P : A k} {v : ℤ}
    (h : IsWeightedHomogeneous w P v) (n : ℕ) :
    IsWeightedHomogeneous w (homogeneousComponent n P) v := by
  intro e he
  rw [coeff_homogeneousComponent] at he
  split at he
  · exact h he
  · contradiction

private theorem arithmetic (m n a b c d x y : ℤ)
    (hm : 2 < m) (hn : 2 < n) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hr : m*y = n*x)
    (hp : a*x+b*y=x) (hq : c*x+d*y=y) (he : a+b=m) (hf : c+d=n) : False := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hr
    rcases hr with h | h <;> omega
  have h₁ : m*a+n*b=m := by
    apply mul_right_cancel₀ hx
    linear_combination m*hp-b*hr
  have h₂ : m*c+n*d=n := by
    apply mul_right_cancel₀ hx
    linear_combination m*hq+(1-d)*hr
  by_cases h : m ≤ n
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hb, mul_pos (by omega : 0 < m) (by omega : 0 < m-1),
      congrArg (m * ·) he]
  · nlinarith [mul_nonneg (show 0 ≤ m-n by omega) hc, mul_pos (by omega : 0 < n) (by omega : 0 < n-1),
      congrArg (n * ·) hf]

private theorem small (F : Fin 2 → A k) (w : Fin 2 → ℤ) (hw : w ≠ 0)
    (h : ∀ i, IsWeightedHomogeneous w (F i) (w i)) (hu : IsUnit (PlaneCoordinate.detJ F)) :
    (F 0).totalDegree ≤ 2 ∨ (F 1).totalDegree ≤ 2 := by
  classical
  by_contra! hn
  let m := (F 0).totalDegree
  let n := (F 1).totalDegree
  have hP : F 0 ≠ 0 := by intro hz; simp [hz] at hn
  have hQ : F 1 ≠ 0 := by intro hz; simp [hz] at hn
  obtain ⟨e,he,hem⟩ := topdata _ hP
  obtain ⟨f,hf,hfn⟩ := topdata _ hQ
  let P := homogeneousComponent m (F 0)
  let Q := homogeneousComponent n (F 1)
  have hP' : P ≠ 0 := by
    intro hz
    have hh := congrArg (fun A : A k => A.coeff e) hz
    simp [P,coeff_homogeneousComponent,hem,m,he] at hh
  have hQ' : Q ≠ 0 := by
    intro hz
    have hh := congrArg (fun A : A k => A.coeff f) hz
    simp [Q,coeff_homogeneousComponent,hfn,n,hf] at hh
  have hj := Conjectures.PlanarJacobian.WeightedLeadingBracket k (F 0) (F 1) 1
    (fun _ => Nat.zero_lt_one) hu (by simp only [Pi.one_apply,weightedTotalDegree_one]; omega)
  simp only [weightedTotalDegree_one] at hj
  change pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = 0 at hj
  have ep := (homogeneousComponent_isHomogeneous m (F 0)).sum_X_mul_pderiv
  have eq := (homogeneousComponent_isHomogeneous n (F 1)).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at ep eq
  change X 0 * pderiv 0 P + X 1 * pderiv 1 P = (m : A k) * P at ep
  change X 0 * pderiv 0 Q + X 1 * pderiv 1 Q = (n : A k) * Q at eq
  have wp := euler (top_weight (h 0) m)
  have wq := euler (top_weight (h 1) n)
  change _ + _ = (w 0 : A k) * P at wp
  change _ + _ = (w 1 : A k) * Q at wq
  have hr : (m : A k) * (w 1 : A k) = (n : A k) * (w 0 : A k) := by
    apply mul_right_cancel₀ (mul_ne_zero hP' hQ')
    calc _ = ((m : A k)*P)*((w 1 : A k)*Q) := by ring
         _ = ((n : A k)*Q)*((w 0 : A k)*P) := by
           rw [← ep, ← eq, ← wp, ← wq]
           change (_ : A k) = _
           linear_combination ((w 1 : A k) - (w 0 : A k))*X 0*X 1*hj
         _ = _ := by ring
  apply arithmetic (m : ℤ) n (e 0) (e 1) (f 0) (f 1) (w 0) (w 1)
  · exact_mod_cast hn.1
  · exact_mod_cast hn.2
  · positivity
  · positivity
  · by_contra! hz
    apply hw
    funext i
    fin_cases i <;> simp_all
  · exact_mod_cast hr
  · exact wsum (h 0) he
  · exact wsum (h 1) hf
  · exact_mod_cast (show e 0 + e 1 = m by simpa [degree_eq_sum, Fin.sum_univ_two] using hem)
  · exact_mod_cast (show f 0 + f 1 = n by simpa [degree_eq_sum, Fin.sum_univ_two] using hfn)

open PlaneCoordinate MvPolynomial
private theorem swapped (P Q : A k) (h : Inv ![P,Q]) : Inv ![Q,P] := by
  let S : Fin 2 → A k := ![X 1, X 0]
  have hS : Inv S := by
    have eqn : comp S S = X := by funext i; fin_cases i <;> simp [comp,S]
    exact ⟨S,eqn,eqn⟩
  have he : comp ![P,Q] S = ![Q,P] := by funext i; fin_cases i <;> simp [S,comp]
  exact he ▸ inv_comp h hS

end PlanarDiagonal

open PlaneCoordinate PlanarDiagonal MvPolynomial in
theorem Conjectures.PlanarJacobian.NoDiagonalGrading : (by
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
    ∀ (w : Fin 2 → ℤ) (F : Fin 2 → A), w ≠ 0 →
    (∀ i, MvPolynomial.IsWeightedHomogeneous w (F i) (w i)) →
    IsUnit (J (F 0) (F 1)) → Inv F) := by
  classical
  intro k _ _ A X J Inv w F hw h hu
  have he : ![F 0, F 1] = F := by funext i; fin_cases i <;> rfl
  rw [← he]
  rcases small F w hw h hu with hm | hn
  · exact Conjectures.PlanarJacobian.QuadraticComponent k (F 0) (F 1) hm hu
  · apply swapped
    apply Conjectures.PlanarJacobian.QuadraticComponent k (F 1) (F 0) hn
    change IsUnit (J (F 1) (F 0))
    have hj : J (F 1) (F 0) = -J (F 0) (F 1) := by dsimp [J]; ring
    rw [hj]
    exact hu.neg

