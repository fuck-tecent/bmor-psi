import Mathlib

namespace NoLinearRestrictionProof
open MvPolynomial
abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def restrictLine (a v : Fin 2 → k) (P : A k) : Polynomial k :=
  eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

noncomputable def bracket (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

end NoLinearRestrictionProof

namespace NoLinearRestrictionProof

open MvPolynomial
variable {k : Type*} [Field k]

private theorem deriv_restrict (a v : Fin 2 → k) (P : A k) :
    (restrictLine a v P).derivative =
      Polynomial.C (v 0) * restrictLine a v (pderiv 0 P) +
      Polynomial.C (v 1) * restrictLine a v (pderiv 1 P) := by
  unfold restrictLine
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]; ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [eval₂_mul, eval₂_add, Polynomial.derivative_mul, hp] <;> ring

theorem tangent_nonzero [CharZero k] (P Q : A k) (a v : Fin 2 → k) (hv : v ≠ 0)
    (hJ : IsUnit (bracket P Q)) (t : k) :
    ¬ ((restrictLine a v P).derivative.eval t = 0 ∧
      (restrictLine a v Q).derivative.eval t = 0) := by
  let E : A k →+* k := (Polynomial.evalRingHom t).comp
    (eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X))
  have hdet : E (pderiv 0 P) * E (pderiv 1 Q) - E (pderiv 1 P) * E (pderiv 0 Q) ≠ 0 := by
    simpa only [bracket, map_sub, map_mul] using (hJ.map E).ne_zero
  rintro ⟨hP, hQ⟩
  simp only [deriv_restrict, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hP hQ
  change v 0 * E (pderiv 0 P) + v 1 * E (pderiv 1 P) = 0 at hP
  change v 0 * E (pderiv 0 Q) + v 1 * E (pderiv 1 Q) = 0 at hQ
  let D := E (pderiv 0 P) * E (pderiv 1 Q) - E (pderiv 1 P) * E (pderiv 0 Q)
  have h0 : v 0 * D = 0 := by
    dsimp only [D]
    linear_combination E (pderiv 1 Q) * hP - E (pderiv 1 P) * hQ
  have h1 : v 1 * D = 0 := by
    dsimp only [D]
    linear_combination E (pderiv 0 P) * hQ - E (pderiv 0 Q) * hP
  apply hv
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hdet
  · exact (mul_eq_zero.mp h1).resolve_right hdet

theorem restrict_eval (a v : Fin 2 → k) (P : A k) (t : k) :
    (restrictLine a v P).eval t = eval (fun j => a j + t * v j) P := by
  change Polynomial.evalRingHom t (eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
  rw [hc]
  change eval _ P = eval _ P
  congr 2
  funext i
  change (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).eval t = _
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]

end NoLinearRestrictionProof

namespace NoLinearRestrictionProof

open Polynomial

theorem affine_of_collision {k : Type*} [Field k] {p : Polynomial k}
    (hd : p.natDegree < 2) {s t : k} (hst : s ≠ t) (he : p.eval s = p.eval t) :
    p.derivative = 0 := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p:=p) (by omega)
  have hab : a * s = a * t := by simpa using he
  have ha : a = 0 := (mul_eq_zero.mp (show a * (s-t) = 0 by rw [mul_sub, hab, sub_self])).resolve_right
    (sub_ne_zero.mpr hst)
  simp [ha]

theorem critical_of_collision {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {p : Polynomial k} {s t : k} (hst : s ≠ t) (he : p.eval s = p.eval t) :
    ∃ u : k, p.derivative.eval u = 0 := by
  by_cases hd : p.natDegree < 2
  · exact ⟨0, by rw [affine_of_collision hd hst he, eval_zero]⟩
  · have hpos : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
    exact IsAlgClosed.exists_root p.derivative (natDegree_pos_iff_degree_pos.mp hpos).ne'

end NoLinearRestrictionProof

namespace NoLinearRestrictionProof
open Polynomial

theorem linear_combination_degree {k : Type*} [Field k] {P Q : Polynomial k}
    {s t a b : k}
    (affine : ∀ H : Polynomial k, H.natDegree ≤ 1 → H.eval s = H.eval t → H.derivative = 0)
    (critical : ∀ H : Polynomial k, H.eval s = H.eval t → ∃ u : k, H.derivative.eval u = 0)
    (hP : P.eval s = P.eval t) (hQ : Q.eval s = Q.eval t)
    (hno : ∀ u : k, ¬ (P.derivative.eval u = 0 ∧ Q.derivative.eval u = 0))
    (hab : a ≠ 0 ∨ b ≠ 0) :
    2 ≤ (C a * P + C b * Q).natDegree := by
  by_contra! low
  have collide : (C a * P + C b * Q).eval s = (C a * P + C b * Q).eval t := by
    simp only [eval_add,eval_mul,eval_C,hP,hQ]
  have zero := affine _ (by omega) collide
  have deriv (u : k) : a * P.derivative.eval u + b * Q.derivative.eval u = 0 := by
    have ev := congrArg (fun f : Polynomial k => f.eval u) zero
    simpa only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,eval_zero] using ev
  rcases hab with ha|hb
  · obtain ⟨u,hu⟩ := critical Q hQ
    have both := deriv u
    rw [hu,mul_zero,add_zero] at both
    exact hno u ⟨(mul_eq_zero.mp both).resolve_left ha,hu⟩
  · obtain ⟨u,hu⟩ := critical P hP
    have both := deriv u
    rw [hu,mul_zero,zero_add] at both
    exact hno u ⟨hu,(mul_eq_zero.mp both).resolve_left hb⟩

end NoLinearRestrictionProof

open NoLinearRestrictionProof in
theorem Conjectures.PlanarJacobian.NoLinearRestriction : (by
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
    let restrict : (Fin 2 → k) → (Fin 2 → k) → A → Polynomial k := fun a v P =>
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P
    let Along : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) → k → Fin 2 → k :=
      fun F a v t i => MvPolynomial.eval (fun j => a j + t * v j) (F i)
    let LineCriterion : Prop := ∀ (F : Fin 2 → A) (a v : Fin 2 → k),
      v ≠ 0 → IsUnit (J (F 0) (F 1)) → Function.Injective (Along F a v) → Inv F
    LineCriterion → ∀ (F : Fin 2 → A) (a v : Fin 2 → k), v ≠ 0 →
      IsUnit (J (F 0) (F 1)) → ¬ Inv F →
      (∃ s t : k, s ≠ t ∧ Along F a v s = Along F a v t) ∧
      (∀ a₀ a₁ : k, a₀ ≠ 0 ∨ a₁ ≠ 0 →
        2 ≤ (restrict a v (MvPolynomial.C a₀ * F 0 + MvPolynomial.C a₁ * F 1)).natDegree)) := by
  intro k _ _ _
  dsimp only
  intro criterion F a v hv hJ bad
  let line := fun (t : k) (i : Fin 2) => MvPolynomial.eval (fun j => a j + t*v j) (F i)
  have coll : ∃ s t : k, s ≠ t ∧ line s = line t := by
    by_contra! none
    apply bad
    apply criterion F a v hv hJ
    intro s t eq
    by_contra ne
    exact none s t ne eq
  refine ⟨coll, ?_⟩
  obtain ⟨s,t,ne,eq⟩ := coll
  intro c d nonzero
  let P := restrictLine a v (F 0)
  let Q := restrictLine a v (F 1)
  have same (i : Fin 2) : (restrictLine a v (F i)).eval s = (restrictLine a v (F i)).eval t := by
    rw [restrict_eval, restrict_eval]
    exact congrFun eq i
  have expr : restrictLine a v (MvPolynomial.C c * F 0 + MvPolynomial.C d * F 1) =
      Polynomial.C c * P + Polynomial.C d * Q := by
    simp only [P,Q,restrictLine,MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]
  change 2 ≤ (restrictLine a v (MvPolynomial.C c * F 0 + MvPolynomial.C d * F 1)).natDegree
  rw [expr]
  exact linear_combination_degree
    (fun H hd he => affine_of_collision (p := H) (by omega) ne he)
    (fun H he => critical_of_collision (p := H) ne he)
    (same 0) (same 1) (tangent_nonzero (F 0) (F 1) a v hv hJ) nonzero
