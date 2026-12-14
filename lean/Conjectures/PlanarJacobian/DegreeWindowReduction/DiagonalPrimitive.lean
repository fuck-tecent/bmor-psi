import Conjectures.PlanarJacobian.DegreeWindowReduction.Embedding
import Mathlib.Tactic.Ring

namespace DegreeWindow
open LaurentAudit MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

private theorem primitive_of_support (F : Plane k) (i j : Fin 2) (ne : j ≠ i)
    (bound : ∀ e ∈ F.support, e j = 0) :
    ∃ A : Plane k, pderiv i A = F ∧ pderiv j A = 0 := by
  let h (e : Exp) := monomial (e+Finsupp.single i 1)
    (F.coeff e / (↑(e i+1) : k))
  refine ⟨∑ e ∈ F.support, h e,?_,?_⟩
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl ?_
    intro e _
    have nz : ((e i+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    unfold h
    rw [pderiv_monomial,add_tsub_cancel_right,Finsupp.add_apply,Finsupp.single_eq_same,
      div_mul_cancel₀ _ nz]
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro e he
    simp [h,pderiv_monomial,ne,bound e he]

private theorem primitive_y (F : Plane k) : ∃ A : Plane k, pderiv 1 A = F := by
  induction F using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨U,hU⟩ := hp
    obtain ⟨V,hV⟩ := hq
    exact ⟨U+V,by rw [map_add,hU,hV]⟩
  | monomial e c =>
    have nz : ((e 1+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨monomial (e+Finsupp.single 1 1) (c / ((e 1+1:ℕ):k)),?_⟩
    rw [pderiv_monomial,add_tsub_cancel_right,Finsupp.add_apply,Finsupp.single_eq_same,
      div_mul_cancel₀ _ nz]

private theorem closed_primitive (U V : Plane k) (eq : pderiv 1 U = pderiv 0 V) :
    ∃ H : Plane k, pderiv 0 H = U ∧ pderiv 1 H = V := by
  obtain ⟨A,hA⟩ := primitive_y V
  let B := U - pderiv 0 A
  have hb : pderiv 1 B = 0 := by
    unfold B
    rw [map_sub,pderiv_comm 1 0,hA,eq,sub_self]
  have bound (e : Exp) (he : e ∈ B.support) : e 1 = 0 := by
    by_contra ne
    let m := e - Finsupp.single 1 1
    have le : Finsupp.single 1 1 ≤ e := by
      intro i
      by_cases h : i = 1
      · subst i; simp; omega
      · simp [Finsupp.single_eq_of_ne h]
    have h := coeff_pderiv (i := 1) B m
    rw [hb,show m+Finsupp.single 1 1=e from tsub_add_cancel_of_le le] at h
    change 0 = B.coeff e * ((m 1:k)+1) at h
    exact (mul_ne_zero (mem_support_iff.mp he)
      (show (m 1:k)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero (m 1))) h.symm
  obtain ⟨T,hx,hy⟩ := primitive_of_support B 0 1 (by decide) bound
  exact ⟨T+A,by rw [map_add,hx]; exact sub_add_cancel _ _,by rw [map_add,hy,zero_add,hA]⟩

theorem diagonal_primitive (P Q : Plane k) {c : k}
    (hj : jac (embed P) (embed Q) = AddMonoidAlgebra.single (0,0) c) :
    ∃ H : L k, jac (embed P) H = AddMonoidAlgebra.single (0,1) c * dy (embed P) := by
  have h : bracket P Q = C c := by
    apply embed_inj
    rw [embed_bracket,hj,C_apply,embed_monomial]
    simp [includeExp]
  unfold bracket at h
  have eq : pderiv 1 (Q * pderiv 0 P - C c * X 1) = pderiv 0 (Q * pderiv 1 P) := by
    rw [map_sub,pderiv_mul,pderiv_C_mul,pderiv_mul,pderiv_comm 1 0,pderiv_X_self,mul_one]
    rw [← h]
    ring
  obtain ⟨H,hx,hy⟩ := closed_primitive _ _ eq
  have e : bracket P H = C c * X 1 * pderiv 1 P := by
    unfold bracket
    rw [hx,hy]
    ring
  refine ⟨embed H,?_⟩
  rw [← embed_bracket,e,map_mul,embed_dy,← pow_one (X 1),C_mul_X_pow_eq_monomial,embed_monomial]
  simp [includeExp]

end DegreeWindow
