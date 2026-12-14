import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion
import Conjectures.PlanarJacobian.DegreeWindowReduction.Minimum
import Mathlib.Algebra.MvPolynomial.CommRing
import Conjectures.PlanarJacobian.CoordinateComponent
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceMap
import Conjectures.PlanarJacobian.DegreeWindowReduction.PositivePeak

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra Polynomial
variable {k : Type*} [Field k] {P : Plane k} {r b j m : ℕ} {c α : k}

def leadingBinomial (c α : k) (r j m : ℕ) : Plane k :=
  MvPolynomial.C c * MvPolynomial.X 1 ^ j *
    (MvPolynomial.X 1 ^ r - MvPolynomial.C α * MvPolynomial.X 0)^m

private theorem line_y (r j : ℕ) :
    RowAt r 1 (embed ((MvPolynomial.X 1 : Plane k)^j)) j (X^j) := by
  rw [MvPolynomial.X_pow_eq_monomial, embed_monomial]
  refine ⟨capped.single _ ?_,?_,pow_ne_zero _ X_ne_zero⟩
  · simp [wt,includeExp]
  · simp [topRow_single,wt,includeExp]
    rw [← C_mul_X_pow_eq_monomial,map_one,one_mul]

private theorem line_binomial (α : k) (hr : 1 < r) :
    RowAt r 1 (embed ((MvPolynomial.X 1 : Plane k)^r -
      MvPolynomial.C α * MvPolynomial.X 0)) r (X^r - C α) := by
  have eq : embed (MvPolynomial.C (-α) * MvPolynomial.X 0 : Plane k) = single (1,0) (-α) := by
    rw [← pow_one (MvPolynomial.X 0), MvPolynomial.C_mul_X_pow_eq_monomial, embed_monomial]
    simp [includeExp]
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, map_add, eq]
  have hy := line_y (k := k) r r
  refine ⟨hy.cap.add (capped.single _ (by simp [wt])),?_,
    X_pow_sub_C_ne_zero (by omega) α⟩
  rw [topRow_add,hy.row]
  rw [topRow_single]
  simp [wt,sub_eq_add_neg]

theorem line_residual [CharZero k] (hr : 1 < r) (hc : c ≠ 0) (ht : j+r*m=b)
    (hp : RowAt r 1 (embed P) b (C c * X^j * (X^r - C α)^m)) :
    ∀ e ∈ (P - leadingBinomial c α r j m).support, r*e 0 + e 1 < b := by
  have a := ((line_y r j).scale (neg_ne_zero.mpr hc)).mul ((line_binomial α hr).pow m)
  rw [Nat.mul_comm m r,ht] at a
  have same : embed (P - leadingBinomial c α r j m) = embed P +
      single (0,0) (-c) * embed ((MvPolynomial.X 1 : Plane k)^j) *
        embed ((MvPolynomial.X 1 : Plane k)^r - MvPolynomial.C α * MvPolynomial.X 0)^m := by
    have ec : embed (MvPolynomial.C c : Plane k) = single (0,0) c := by
      change embed (MvPolynomial.monomial 0 c) = _
      rw [embed_monomial]
      simp [includeExp]
    unfold leadingBinomial
    rw [map_sub, map_mul,map_mul,ec,map_pow _ _ m,single_neg,neg_mul,neg_mul,sub_eq_add_neg]
  have cap : capped r 1 ((b:ℤ)-1) (embed (P - leadingBinomial c α r j m)) := by
    rw [same]
    apply (hp.cap.add a.cap).lower (by omega)
    rw [topRow_add,hp.row,a.row,map_neg,neg_mul,neg_mul,add_neg_cancel]
  intro e he
  have mem : includeExp e ∈ (embed (P - leadingBinomial c α r j m)).coeff.support := by
    rw [support_embed_eq]
    exact Finset.mem_image_of_mem _ he
  have h := cap _ mem
  change (r:ℤ)*e 0 + 1*(e 1:ℤ) ≤ (b:ℤ)-1 at h
  rw [one_mul] at h
  exact_mod_cast (show (r:ℤ)*e 0 + (e 1:ℤ) < (b:ℤ) by omega)

end DegreeWindow
end

noncomputable section
namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]

def horizontal (c : k) (r : ℕ) : Fin 2 → MvPolynomial (Fin 2) k :=
  ![X 0 - C c * X 1 ^ r, X 1]

/-- A single linear factor in the edge variable and a strict bound
on the remaining terms. -/
def PureEdge (P : MvPolynomial (Fin 2) k) (c : k) (r : ℕ) : Prop :=
  ∃ (a : k) (m : ℕ) (R : MvPolynomial (Fin 2) k), m < P.totalDegree ∧
    P = C a * (X 0 + C c * X 1 ^ r)^m + R ∧
    ∀ e ∈ R.support, r * e 0 + e 1 < P.totalDegree

theorem PureEdge.lower {P : MvPolynomial (Fin 2) k} {c : k} {r : ℕ}
    (edge : PureEdge P c r) (hr : 1 < r) :
    (bind₁ (horizontal c r) P).totalDegree < P.totalDegree := by
  obtain ⟨a,m,R,hm,eq,low⟩ := edge
  let H := horizontal c r
  have h0 : H 0 ≠ 0 := by
    have hp := (triangular_mutual c r).symm.inverse_positive 0
    change 0 < (H 0).totalDegree at hp
    intro hz
    simp [hz] at hp
  have ub : (H 0).totalDegree ≤ r := by
    apply le_trans (totalDegree_sub _ _)
    apply max_le
    · rw [totalDegree_X]; omega
    · apply le_trans (totalDegree_mul _ _)
      rw [totalDegree_C,zero_add]
      exact (totalDegree_pow _ _).trans (by simp)
  have small : (bind₁ H R).totalDegree < P.totalDegree := by
    conv_lhs => rw [R.as_sum, map_sum]
    apply lt_of_le_of_lt (totalDegree_finsetSum ..)
    apply (Finset.sup_lt_iff (by omega : 0 < P.totalDegree)).mpr
    intro e he
    rw [rectangle_term_degree H h0 (X_ne_zero 1) e (mem_support_iff.mp he),
      show (H 1).totalDegree = 1 by simp [H,horizontal], mul_one]
    have h := Nat.mul_le_mul_right (e 0) ub
    rw [Nat.mul_comm (e 0)]
    exact lt_of_le_of_lt (Nat.add_le_add_right h _) (low e he)
  have top : bind₁ H (X 0 + C c * X 1 ^ r) = X 0 := by simp [H,horizontal]
  change (bind₁ H P).totalDegree < P.totalDegree
  conv_lhs => rw [eq, map_add, map_mul, map_pow, top, bind₁_C_right]
  refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ small)
  apply lt_of_le_of_lt (totalDegree_mul _ _)
  rw [totalDegree_C,zero_add]
  exact lt_of_le_of_lt (totalDegree_pow _ _) (by simpa using hm)

theorem MinimalPair.no_pure_edge {P Q : MvPolynomial (Fin 2) k} {c : k} {r : ℕ}
    (s : MinimalPair P Q) (hr : 1 < r) (p : PureEdge P c r) (q : PureEdge Q c r) :
    False := by
  exact (Nat.add_lt_add (p.lower hr) (q.lower hr)).not_ge (s.shear_bound c r)

end DegreeWindow
end

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] {P : Plane k} {c α : k} {r j m b : ℕ}

theorem horizontal_bound (u : k) (hr : 1 < r)
    (h : ∀ e ∈ P.support, r*e 0 + e 1 ≤ b) :
    (bind₁ (horizontal u r) P).totalDegree ≤ b := by
  let H := horizontal u r
  have h0 : H 0 ≠ 0 := by
    have hp := (triangular_mutual u r).symm.inverse_positive 0
    change 0 < (H 0).totalDegree at hp
    intro hz
    simp [hz] at hp
  have ub : (H 0).totalDegree ≤ r := by
    apply le_trans (totalDegree_sub _ _)
    apply max_le
    · rw [totalDegree_X]; omega
    · apply le_trans (totalDegree_mul _ _)
      rw [totalDegree_C,zero_add]
      exact (totalDegree_pow _ _).trans (by simp)
  change (bind₁ H P).totalDegree ≤ b
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [rectangle_term_degree H h0 (X_ne_zero 1) e (mem_support_iff.mp he),
    show (H 1).totalDegree = 1 by simp [H,horizontal], mul_one, Nat.mul_comm (e 0)]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (e 0) ub) _).trans (h e he)

private theorem horizontal_binomial (ha : α ≠ 0) (c : k) (r j m : ℕ) :
    (bind₁ (horizontal (-α⁻¹) r) (leadingBinomial c α r j m)).totalDegree ≤ j+m := by
  let H := horizontal (-α⁻¹) r
  have eq : bind₁ H (X 1 ^ r - C α * X 0) = -(C α * X 0) := by
    have inv : (C α : Plane k) * C α⁻¹ = 1 := by
      rw [← map_mul,mul_inv_cancel₀ ha,map_one]
    simp only [map_sub,map_pow,map_mul,bind₁_X_right,bind₁_C_right]
    change X 1 ^ r - C α * (X 0 - C (-α⁻¹) * X 1 ^ r) = _
    rw [map_neg,mul_sub, ← mul_assoc, mul_neg,inv]
    ring
  change (bind₁ H (leadingBinomial c α r j m)).totalDegree ≤ j+m
  rw [leadingBinomial,map_mul,map_pow _ _ m,eq,map_mul,bind₁_C_right,
    map_pow,bind₁_X_right]
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (by simp [H,horizontal])
  · apply (totalDegree_pow _ _).trans
    rw [totalDegree_neg]
    have bound := totalDegree_mul (C α : Plane k) (X 0)
    rw [totalDegree_C,totalDegree_X,zero_add] at bound
    simpa using Nat.mul_le_mul_left m bound

theorem horizontal_drop [CharZero k] (hr : 1 < r) (hc : c ≠ 0) (ha : α ≠ 0) (hm : 0 < m)
    (ht : j+r*m=b) (hp : RowAt r 1 (embed P) b
      (Polynomial.C c * Polynomial.X^j * (Polynomial.X^r - Polynomial.C α)^m)) :
    (bind₁ (horizontal (-α⁻¹) r) P).totalDegree < b := by
  have sm := line_residual hr hc ht hp
  have pos := Nat.mul_lt_mul_of_pos_right hr hm
  rw [one_mul] at pos
  have le := horizontal_bound (P := P-leadingBinomial c α r j m) (b := b-1)
    (-α⁻¹) hr (fun e he => by have := sm e he; omega)
  have eq : P = leadingBinomial c α r j m + (P-leadingBinomial c α r j m) := by
    rw [add_comm,sub_add_cancel]
  conv_lhs => rw [eq,map_add]
  exact (totalDegree_add _ _).trans_lt
    (max_lt ((horizontal_binomial ha c r j m).trans_lt (by omega)) (by omega))

end DegreeWindow

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] {P Q : Plane k}

theorem invertiblePair.comm (h : invertiblePair P Q) : invertiblePair Q P := by
  obtain ⟨J,hj⟩ := h
  have m : Mutual ![P,Q] J := hj
  have b := m.comp flipXY_mutual
  have e : (fun i => bind₁ ![P,Q] (flipXY i)) = ![Q,P] := by
    funext i
    fin_cases i <;> simp [flipXY,switchVar]
  rw [e] at b
  exact ⟨_,b⟩

theorem MinimalPair.swap (s : MinimalPair P Q) : MinimalPair Q P := by
  refine ⟨?_, fun h => s.bad h.comm, ?_⟩
  · rw [mul_comm (pderiv 0 Q),mul_comm (pderiv 1 Q),← neg_sub]
    exact s.jacobian.neg
  · intro H J h
    rw [Nat.add_comm, Nat.add_comm (bind₁ H Q).totalDegree]
    exact s.least H J h

theorem MinimalPair.x_term [CharZero k] (s : MinimalPair P Q) :
    ∃ e ∈ P.support, 0 < e 0 := by
  by_contra! h
  have dx : pderiv 0 P = 0 := by
    conv_lhs => rw [P.as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e he
    simp [pderiv_monomial, Nat.eq_zero_of_le_zero (h e he)]
  have hj := s.jacobian.neg
  rw [dx,zero_mul,zero_sub,neg_neg] at hj
  have hu : IsUnit (pderiv 1 P) := ((Commute.all _ _).isUnit_mul_iff.mp hj).1
  have inv : invertiblePair (X 0) P :=
    PlaneCoordinate.tri_inv PlaneCoordinate.fix_independent P hu
  exact s.bad (Conjectures.PlanarJacobian.CoordinateComponent k P Q (X 0) inv.comm s.jacobian)

end DegreeWindow

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] {P Q : Plane k} {a b : ℕ}

theorem Peak.flip (p : Peak P a b) : Peak (bind₁ flipXY P) b a := by
  constructor
  · rw [flipXY_degree,p.degree,Nat.add_comm]
  · obtain ⟨e,he,x,y⟩ := p.corner
    rw [flipXY_support]
    have h := switchVar_coords e
    exact ⟨_,Finset.mem_image_of_mem _ he,h.1.trans y,h.2.trans x⟩
  · rw [flipXY_support,flipXY_degree]
    intro u hu h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x,y⟩ := switchVar_coords e
    rw [x,y,Nat.add_comm] at h
    exact ⟨x.trans (p.sole e he h).2,y.trans (p.sole e he h).1⟩

variable [CharZero k] [IsAlgClosed k]

theorem Peak.right (p : Peak P a b) (s : MinimalPair P Q) :
    ∀ e ∈ P.support, e 0 ≤ a := by
  by_contra! bad
  obtain ⟨az,r,f,hr,row,_,bound,c,α,j,m,hc,ha,hm,ht,eq⟩ := p.first_right_shape s bad
  rw [eq] at row
  have lt := horizontal_drop hr hc ha hm ht row
  rw [← show P.totalDegree = b by rw [p.degree,az,zero_add]] at lt
  exact (Nat.add_lt_add_of_lt_of_le lt (horizontal_bound (-α⁻¹) hr bound)).not_ge
    (s.shear_bound (-α⁻¹) r)

theorem Peak.box (p : Peak P a b) (s : MinimalPair P Q) :
    Box P a b ∧ 0 < a ∧ 0 < b := by
  have h := p.right s
  have g := p.flip.right s.flip
  rw [flipXY_support] at g
  obtain ⟨e,he,pe⟩ := s.x_term
  obtain ⟨u,hu,pu⟩ := s.flip.x_term
  rw [flipXY_support] at hu
  refine ⟨⟨?_,p.corner⟩,pe.trans_le (h _ he),pu.trans_le (g _ hu)⟩
  intro i hi
  exact ⟨h i hi, (switchVar_coords i).1 ▸ g _ (Finset.mem_image_of_mem _ hi)⟩

end DegreeWindow
