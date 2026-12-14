import Conjectures.PlanarJacobian.DegreeWindowReduction.Centering9
import Conjectures.PlanarJacobian.DegreeWindowReduction.Descent9

/-! Complete the square and cube and apply the right-face obstruction. -/
namespace DegreeWindow
open Polynomial
noncomputable section

private theorem completeChart9 {R : Type*} [CommRing R] (P Q A B D E a b s l w : R)
    (ha : 2*a = A) (hb : 2*b = D) (hs : 3*s = B + a^2)
    (hl : l = E + 2*a*b - 3*s^2) (hw : w = b^2-s^3-l*s) :
    (Q-a*P-b)^2 - (P-(-s))^3 - l*(P-(-s)) =
      Q^2-P^3-A*(P*Q)-B*P^2-D*Q-E*P + w := by
  linear_combination -(P*Q)*ha - Q*hb - P^2*hs - P*hl - hw

variable {k : Type*} [Field k] [CharZero k]

private theorem findShifts9 (A B D E : k) :
    ∃ a b s l w : k, 2*a = A ∧ 2*b = D ∧ 3*s = B+a^2 ∧
      l = E + 2*a*b - 3*s^2 ∧ w = b^2 - s^3 - l*s := by
  let a := A/2
  let b := D/2
  let s := (B+a^2)/3
  let l := E+2*a*b-3*s^2
  refine ⟨a,b,s,l,b^2-s^3-l*s,?_,?_,?_,rfl,rfl⟩
  · exact mul_div_cancel₀ A (by norm_num)
  · exact mul_div_cancel₀ D (by norm_num)
  · exact mul_div_cancel₀ _ (by norm_num)

omit [CharZero k] in
theorem constantShift9 (P : Polynomial (Polynomial k)) (s : k) (i : ℕ) (hi : 0 < i) :
    (P-C (C (-s))).coeff i = P.coeff i := by
  rw [coeff_sub, coeff_C, ite_eq_right hi.ne', sub_zero]

omit [CharZero k] in
theorem shiftJac9 (P Q : Polynomial (Polynomial k)) (s a b : k) :
    jac9 (P-C (C (-s))) (Q-C (C a)*P-C (C b)) = jac9 P Q := by
  have swap (f g : Polynomial (Polynomial k)) : jac9 f g = -jac9 g f := by
    unfold jac9
    ring
  rw [swap, jacSub9, jacScalar9, sub_zero, swap _ P, neg_neg,
    jacSub9, jacScalar9, sub_zero, jacSub9, jacProduct9, jacScalar9,
    jacSelf9, zero_mul, mul_zero, zero_add, sub_zero]

theorem lowDefect9 (P Q : Polynomial (Polynomial k))
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hp6 : P.coeff 6 = (face9 k)^2) (hq9 : Q.coeff 9 = (face9 k)^3)
    (hj : (jac9 P Q).natDegree ≤ 1) :
    ∃ s a b l : k, ((Q-C (C a)*P-C (C b))^2 - (P-C (C (-s)))^3 -
      C (C l)*(P-C (C (-s)))).natDegree ≤ 5 := by
  obtain ⟨A,B,D,E,hW⟩ := reduceDefect9 P Q hp hq hp6 hq9 hj
  obtain ⟨a,b,s,l,w,ha,hb,hs,hl,hw⟩ := findShifts9 A B D E
  let CC : k →+* Polynomial (Polynomial k) := C.comp (C : k →+* k[X])
  have ea := congrArg CC ha
  have eb := congrArg CC hb
  have es := congrArg CC hs
  have el := congrArg CC hl
  have ew := congrArg CC hw
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at ea eb es el ew
  have eq := completeChart9 P Q (CC A) (CC B) (CC D) (CC E) (CC a) (CC b) (CC s) (CC l)
    (CC w) ea eb es el ew
  rw [← map_neg] at eq
  refine ⟨s,a,b,l,?_⟩
  change ((Q-CC a*P-CC b)^2 - (P-CC (-s))^3 - CC l*(P-CC (-s))).natDegree ≤ 5
  rw [eq]
  exact natDegree_add_le_of_degree_le hW ((natDegree_C (C w)).le.trans (by decide))

omit [CharZero k] in
theorem reducedBracket9 (P Q : Polynomial (Polynomial k)) (l : k) :
    jac9 P (Q^2-P^3-C (C l)*P) = 2*Q*jac9 P Q := by
  rw [jacSub9, jacCusp9, jacProduct9, jacScalar9, jacSelf9,
    zero_mul, mul_zero, zero_add, sub_zero]

omit [CharZero k] in
theorem shiftBracket10 (P Q : Polynomial (Polynomial k)) (s a b l u : k)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9) (hq9 : Q.coeff 9 = (face9 k)^3)
    (hj : (jac9 P Q).natDegree ≤ 1) (hc : (jac9 P Q).coeff 1 = C (-455*u)) :
    let p := P-C (C (-s))
    let q := Q-C (C a)*P-C (C b)
    (jac9 p (q^2-p^3-C (C l)*p)).coeff 10 = 2*C (-455*u)*(face9 k)^3 := by
  let q := Q-C (C a)*P-C (C b)
  have hlow : (C (C a)*P).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (natDegree_C _).le hp
  have hlow' : (C (C b)).natDegree ≤ 0 := (natDegree_C _).le
  have hd : q.natDegree ≤ 9 := natDegree_sub_le_of_le
    (natDegree_sub_le_of_le hq hlow) hlow'
  have hcq : q.coeff 9 = (face9 k)^3 := by
    rw [show q = Q-C (C a)*P-C (C b) by rfl, coeff_sub, coeff_sub,
      coeff_eq_zero_of_natDegree_lt (hlow.trans_lt (by decide : 6 < 9)),
      coeff_eq_zero_of_natDegree_lt (hlow'.trans_lt (by decide : 0 < 9)), sub_zero, sub_zero, hq9]
  dsimp only
  rw [reducedBracket9, shiftJac9, mul_assoc, coeff_ofNat_mul,
    coeff_mul_add_eq_of_natDegree_le hd hj, hcq, hc]
  ring

/-- A pair on the normalized (9,27) chart cannot have a Jacobian linear
in the outer variable with nonzero constant leading coefficient. -/
theorem excludeChart9 [IsAlgClosed k] (P Q : Polynomial (Polynomial k)) {mu : k} (hm : mu ≠ 0)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hp6 : P.coeff 6 = (face9 k)^2) (hq9 : Q.coeff 9 = (face9 k)^3)
    (h₅ : (P.coeff 5).natDegree ≤ 17) (h₄ : (P.coeff 4).natDegree ≤ 17)
    (h₃ : (P.coeff 3).natDegree ≤ 17)
    (v₅ : X^13 ∣ P.coeff 5) (v₄ : X^10 ∣ P.coeff 4) (v₃ : X^7 ∣ P.coeff 3)
    (hj : (jac9 P Q).natDegree ≤ 1) (hc : (jac9 P Q).coeff 1 = C mu) : False := by
  let u := mu / (-455)
  have hu : u ≠ 0 := div_ne_zero hm (by norm_num)
  have hc' : (jac9 P Q).coeff 1 = C (-455*u) := by
    rw [show -455*u = mu from mul_div_cancel₀ mu (by norm_num)]
    exact hc
  obtain ⟨s,a,b,l,hW⟩ := lowDefect9 P Q hp hq hp6 hq9 hj
  have hd : (P-C (C (-s))).natDegree ≤ 6 :=
    natDegree_sub_le_of_le hp (natDegree_C _).le
  refine excludeSexticChart9 hu (P-C (C (-s))) (Q-C (C a)*P-C (C b)) _ (C l)
    hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl hW (shiftBracket10 P Q s a b l u hp hq hq9 hj hc')
  · rwa [constantShift9 P s 6 (by decide)]
  · rwa [constantShift9 P s 5 (by decide)]
  · rwa [constantShift9 P s 4 (by decide)]
  · rwa [constantShift9 P s 3 (by decide)]
  · rwa [constantShift9 P s 5 (by decide)]
  · rwa [constantShift9 P s 4 (by decide)]
  · rwa [constantShift9 P s 3 (by decide)]

end
end DegreeWindow
