import Conjectures.PlanarJacobian.InverseDescent
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Coordinate transport and degree reduction are adapted from the verified
-- CoordinateComponent and DegreeLoweringShear modules by irosphis.
namespace FourLayerSupport

namespace PlaneCoordinate

abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def comp (F G : Fin 2 → A k) : Fin 2 → A k :=
  fun i => MvPolynomial.bind₁ F (G i)

noncomputable def detJ (F : Fin 2 → A k) : A k :=
  MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
  MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)

def Inv (F : Fin 2 → A k) : Prop :=
  ∃ G : Fin 2 → A k, comp F G = MvPolynomial.X ∧ comp G F = MvPolynomial.X

end PlaneCoordinate

namespace PlaneCoordinate

open MvPolynomial

variable {k : Type*} [Field k]

private theorem derivative_bind (F : Fin 2 → A k) (P : A k) (i : Fin 2) :
    pderiv i (bind₁ F P) =
      pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;>
      simp [hp] <;> ring

theorem det_comp (F G : Fin 2 → A k) :
    detJ (comp F G) = detJ F * MvPolynomial.bind₁ F (detJ G) := by
  unfold detJ comp
  simp only [derivative_bind, map_sub, map_mul]
  ring

theorem det_id : detJ (MvPolynomial.X : Fin 2 → A k) = 1 := by
  simp [detJ]

end PlaneCoordinate

namespace PlaneCoordinate

open MvPolynomial

theorem fix_independent {k : Type*} [Field k] [CharZero k] (B : A k)
    (hB : pderiv 1 B = 0) (R : A k) :
    bind₁ (![X 0, R] : Fin 2 → A k) B = B := by
  classical
  have support_zero (d : Fin 2 →₀ ℕ) (hd : d ∈ B.support) : d 1 = 0 := by
    by_contra hn
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
      intro i
      by_cases hi : i = 1
      · subst i
        simp only [Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hi]
    let m : Fin 2 →₀ ℕ := d - Finsupp.single 1 1
    have eq := coeff_pderiv (i := (1 : Fin 2)) B m
    rw [hB, show m + Finsupp.single 1 1 = d from tsub_add_cancel_of_le hle] at eq
    change 0 = B.coeff d * ((m 1 : k) + 1) at eq
    have hnz : ((m 1 : k) + 1) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero (m 1))
    exact (mul_ne_zero (mem_support_iff.mp hd) hnz) eq.symm
  let f : Fin 2 → A k := ![X 0,R]
  change bind₁ f B = B
  calc
    bind₁ f B = ∑ d ∈ B.support, bind₁ f (monomial d (B.coeff d)) := by
      rw [← map_sum, ← B.as_sum]
    _ = ∑ d ∈ B.support, monomial d (B.coeff d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [bind₁_monomial, monomial_eq]
      congr 1
      apply Finsupp.prod_congr
      intro i hi
      fin_cases i
      · rfl
      · exact False.elim ((Finsupp.mem_support_iff.mp hi) (support_zero d hd))
    _ = B := B.as_sum.symm

end PlaneCoordinate

namespace PlaneCoordinate
open MvPolynomial

theorem tri_inv {k : Type*} [Field k]
    (fixB : ∀ B : A k, pderiv 1 B = 0 → ∀ R : A k,
      bind₁ (![X 0, R] : Fin 2 → A k) B = B)
    (R : A k) (hu : IsUnit (pderiv 1 R)) : Inv (![X 0, R] : Fin 2 → A k) := by
  obtain ⟨c,hc,hder⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  let B := R - C c * X (1 : Fin 2)
  have hz : pderiv 1 B = 0 := by simp [B, hder]
  have hR : R = C c * X (1 : Fin 2) + B := by dsimp [B]; ring
  let T : A k := C c⁻¹ * (X 1 - B)
  have cinv : (C c : A k) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc.ne_zero, map_one]
  have ic : (C c⁻¹ : A k) * C c = 1 := by rw [mul_comm]; exact cinv
  refine ⟨![X 0,T], ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [comp]
    · change bind₁ (![X 0,R] : Fin 2 → A k) T = X 1
      dsimp only [T]
      rw [map_mul, bind₁_C_right, map_sub, bind₁_X_right, fixB B hz R]
      change C c⁻¹ * (R-B) = X 1
      rw [show R-B = C c * X 1 by rw [hR,add_sub_cancel_right], ←mul_assoc, ic,one_mul]
  · funext i
    fin_cases i
    · simp [comp]
    · change bind₁ (![X 0,T] : Fin 2 → A k) R = X 1
      calc
        _ = bind₁ (![X 0,T] : Fin 2 → A k) (C c * X 1 + B) := congrArg _ hR
        _ = C c * T + B := by rw [map_add,map_mul,bind₁_C_right,bind₁_X_right,fixB B hz T]; rfl
        _ = _ := by dsimp only [T]; rw [←mul_assoc,cinv,one_mul,sub_add_cancel]

end PlaneCoordinate

namespace PlaneCoordinate
open MvPolynomial
variable {k : Type*} [Field k]

theorem comp_assoc (F G H : Fin 2 → A k) : comp (comp F G) H = comp F (comp G H) := by
  funext i
  exact (bind₁_bind₁ G F (H i)).symm

theorem comp_id (F : Fin 2 → A k) : comp F X = F := by
  funext i
  exact bind₁_X_right F i

theorem id_comp (F : Fin 2 → A k) : comp X F = F := by
  funext i
  simp [comp, bind₁_X_left]

theorem inv_comp {F G : Fin 2 → A k} (hF : Inv F) (hG : Inv G) : Inv (comp F G) := by
  obtain ⟨T,hFT,hTF⟩ := hF
  obtain ⟨U,hGU,hUG⟩ := hG
  refine ⟨comp U T, ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc G U T, hGU, id_comp, hFT]
  · rw [comp_assoc, ← comp_assoc T F G, hTF, id_comp, hUG]

theorem transport {P Q T : A k}
    (chain : ∀ F G : Fin 2 → A k, detJ (comp F G) = detJ F * bind₁ F (detJ G))
    (identity : detJ (X : Fin 2 → A k) = 1)
    (tri : ∀ R : A k, IsUnit (pderiv 1 R) → Inv (![X 0, R] : Fin 2 → A k))
    (h : Inv (![P,T] : Fin 2 → A k)) (hQ : IsUnit (detJ (![P,Q] : Fin 2 → A k))) :
    Inv (![P,Q] : Fin 2 → A k) := by
  obtain ⟨G, hFG, hGF⟩ := h
  let F : Fin 2 → A k := ![P,T]
  let B : Fin 2 → A k := ![P,Q]
  have d : detJ G * bind₁ G (detJ F) = 1 := (chain G F).symm.trans ((congrArg detJ hGF).trans identity)
  have unitG : IsUnit (detJ G) := isUnit_of_mul_isUnit_left (d ▸ isUnit_one)
  have unitGB : IsUnit (detJ (comp G B)) := by
    rw [chain]
    exact unitG.mul (hQ.map (bind₁ G))
  have first : bind₁ G P = X 0 := congrFun hGF 0
  have form : comp G B = ![X 0, bind₁ G Q] := by
    funext i
    fin_cases i
    · exact first
    · rfl
  rw [form] at unitGB
  have u : IsUnit (pderiv 1 (bind₁ G Q)) := by
    simpa [detJ] using unitGB
  have gb : Inv (comp G B) := form ▸ tri _ u
  have all := inv_comp (show Inv F from ⟨G,hFG,hGF⟩) gb
  rwa [← comp_assoc, show comp F G = X from hFG, id_comp] at all
end PlaneCoordinate

open PlaneCoordinate in
theorem coordinateComponent : (by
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
    ∀ P Q T : A, Inv ![P, T] → IsUnit (J P Q) → Inv ![P, Q]) := by
  intro k _ _
  dsimp only
  intro P Q T hInv hJac
  exact transport det_comp det_id (tri_inv fix_independent) (P := P) (Q := Q) (T := T) hInv hJac

/-!
The coefficient argument below specializes the proof of
`Conjectures.PlanarJacobian.WeightedLeadingBracket` by @zhupengshao-star,
commit 01c1a80c0d87b9c0904a0991f1db467c89a22f60, to ordinary total degree.
-/

namespace ShearTop

open MvPolynomial Finsupp

variable {k : Type*} [Field k]

private theorem top_partial_product_coeff (P Q : MvPolynomial (Fin 2) k)
    (i j : Fin 2) (d : Fin 2 →₀ ℕ) :
    (pderiv i (homogeneousComponent P.totalDegree P) *
      pderiv j (homogeneousComponent Q.totalDegree Q)).coeff d =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P * pderiv j Q).coeff d else 0 := by
  classical
  simp only [coeff_mul]
  have summand (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
      (pderiv i (homogeneousComponent P.totalDegree P)).coeff x.1 *
        (pderiv j (homogeneousComponent Q.totalDegree Q)).coeff x.2 =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P).coeff x.1 * (pderiv j Q).coeff x.2 else 0 := by
    have he := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    rw [map_add] at he
    simp only [coeff_pderiv, coeff_homogeneousComponent, map_add, degree_single]
    by_cases hp : P.coeff (x.1 + single i 1) = 0
    · simp [hp, apply_ite]
    by_cases hq : Q.coeff (x.2 + single j 1) = 0
    · simp [hq]
    have hp' : (x.1 + single i 1).degree ≤ P.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hp)
    have hq' : (x.2 + single j 1).degree ≤ Q.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    simp only [map_add, degree_single] at hp' hq'
    split_ifs <;> first | rfl | omega | simp_all
  rw [Finset.sum_congr rfl summand]
  split <;> simp_all

theorem leading_bracket_zero (P Q : MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (hdeg : 2 < P.totalDegree + Q.totalDegree) :
    let U := homogeneousComponent P.totalDegree P
    let V := homogeneousComponent Q.totalDegree Q
    pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V = 0 := by
  classical
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hJ
  dsimp only
  ext d
  rw [coeff_sub, top_partial_product_coeff, top_partial_product_coeff]
  change _ - _ = (0 : k)
  split_ifs with hd
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_add] at hd
      omega
    simpa only [coeff_sub, coeff_C_of_ne_zero hd0] using
      congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff d) hc
  · simp

end ShearTop

namespace ShearProof
open MvPolynomial
abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

noncomputable def dehom {k : Type*} [Field k] (H : A k) : Polynomial k :=
  aeval (![Polynomial.X,1] : Fin 2 → Polynomial k) H

private lemma derivative_dehom {k : Type*} [Field k] (H : A k) :
    (dehom H).derivative = dehom (pderiv 0 H) := by
  unfold dehom
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    fin_cases i <;> simp [Polynomial.derivative_mul,hf]
    ring

private lemma euler_dehom {k : Type*} [Field k] {H : A k} {d : ℕ} (hh : H.IsHomogeneous d) :
    Polynomial.X * (dehom H).derivative + dehom (pderiv 1 H) = (d : Polynomial k) * dehom H := by
  have h := congrArg (aeval (![Polynomial.X,1] : Fin 2 → Polynomial k)) hh.sum_X_mul_pderiv
  rw [derivative_dehom]
  simpa [Fin.sum_univ_two,nsmul_eq_mul,dehom] using h

theorem dehom_differential {k : Type*} [Field k] [CharZero k] {U V : A k} {m r : ℕ}
    (hm : 0 < m) (hU : U.IsHomogeneous m) (hV : V.IsHomogeneous (m*r))
    (hjac : pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V = 0) :
    (dehom V).derivative * dehom U =
      Polynomial.C (r:k) * (dehom U).derivative * dehom V := by
  have juv := congrArg (aeval (![Polynomial.X,1] : Fin 2 → Polynomial k)) hjac
  change _ = aeval _ (0 : A k) at juv
  simp only [map_zero,map_sub,map_mul] at juv
  change dehom (pderiv 0 U) * dehom (pderiv 1 V) -
    dehom (pderiv 1 U) * dehom (pderiv 0 V) = 0 at juv
  rw [← derivative_dehom, ← derivative_dehom] at juv
  have eu := euler_dehom hU
  have ev := euler_dehom hV
  rw [Nat.cast_mul] at ev
  rw [show Polynomial.C (r:k) = (r:Polynomial k) by simp]
  apply mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:Polynomial k) ≠ 0)
  linear_combination -(dehom V).derivative * eu + (dehom U).derivative * ev - juv

end ShearProof

namespace ShearProof

noncomputable def dehom' {k : Type*} [CommSemiring k] :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, 1]

theorem dehom_inj_of_isHomogeneous {k : Type*} [CommSemiring k] {m : ℕ}
    {U V : MvPolynomial (Fin 2) k} (hU : U.IsHomogeneous m) (hV : V.IsHomogeneous m)
    (hUV : dehom' U = dehom' V) : U = V :=
  (Polynomial.homogenize_eq_of_isHomogeneous hU rfl).symm.trans
    (Polynomial.homogenize_eq_of_isHomogeneous hV hUV.symm)

end ShearProof

namespace ShearUnivar

open Polynomial

private theorem constant_of_dvd_derivative {k : Type*} [Field k] [CharZero k]
    (p : Polynomial k) (h : p ∣ p.derivative) : p = C (p.coeff 0) := by
  apply eq_C_of_derivative_eq_zero
  by_contra hd
  exact (natDegree_derivative_lt (derivative_ne_zero.mp hd)).not_ge (natDegree_le_of_dvd h hd)

set_option maxHeartbeats 800000 in
theorem proportional_of_wronskian {k : Type*} [Field k] [CharZero k]
    {u v : Polynomial k} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v = v.derivative*u) : ∃ c : k, c ≠ 0 ∧ u = C c * v := by
  classical
  let d := GCDMonoid.gcd u v
  let x := u / d
  let y := v / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hv
  have dx : d*x = u := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have dy : d*y = v := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have cop : IsCoprime x y := isCoprime_div_gcd_div_gcd hv
  have he : (d*x).derivative*(d*y) = (d*y).derivative*(d*x) := by rwa [dx,dy]
  simp only [derivative_mul] at he
  have hs : (d*d)*(x.derivative*y) = (d*d)*(y.derivative*x) := by
    linear_combination he
  have hc := mul_left_cancel₀ (mul_ne_zero hd hd) hs
  have hxd : x ∣ x.derivative*y := by rw [hc]; exact dvd_mul_left _ _
  have hyd : y ∣ y.derivative*x := by rw [← hc]; exact dvd_mul_left _ _
  have hx := constant_of_dvd_derivative x (cop.dvd_of_dvd_mul_right hxd)
  have hy := constant_of_dvd_derivative y (cop.symm.dvd_of_dvd_mul_right hyd)
  have hx0 : x.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,C_0] at hx
    exact hu (by rw [← dx,hx,mul_zero])
  have hy0 : y.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,C_0] at hy
    exact hv (by rw [← dy,hy,mul_zero])
  refine ⟨x.coeff 0/y.coeff 0, div_ne_zero hx0 hy0, ?_⟩
  have hr : C (x.coeff 0 / y.coeff 0) * C (y.coeff 0) = C (x.coeff 0) := by
    rw [← C_mul, div_mul_cancel₀ _ hy0]
  calc
    u = d*(C (x.coeff 0)) := dx.symm.trans (congrArg (d * ·) hx)
    _ = C (x.coeff 0/y.coeff 0) * (d * C (y.coeff 0)) := by rw [← hr]; ring
    _ = C (x.coeff 0/y.coeff 0) * v := by rw [← hy, dy]

theorem power_of_derivative_relation {k : Type*} [Field k] [CharZero k] {p q : Polynomial k}
    (r : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.derivative*p = C (r:k)*p.derivative*q) :
    ∃ c : k, c ≠ 0 ∧ q = C c * p^r := by
  apply proportional_of_wronskian hq (pow_ne_zero _ hp)
  cases r with
  | zero =>
    have hz : q.derivative * p = 0 := by simpa using h
    simp [(mul_eq_zero.mp hz).resolve_right hp]
  | succ r =>
    rw [derivative_pow_succ, pow_succ]
    push_cast at h
    linear_combination p^r * h

end ShearUnivar

namespace ShearDegree
open MvPolynomial
variable {k : Type*} [Field k]
abbrev Pol (k : Type*) [Field k] := MvPolynomial (Fin 2) k

theorem low (P : Pol k) (h : 0 < P.totalDegree) :
    (P - homogeneousComponent P.totalDegree P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff h]
  intro d hd
  have hc := mem_support_iff.mp hd
  rw [coeff_sub, coeff_homogeneousComponent] at hc
  by_cases he : d.degree = P.totalDegree
  · simp [he] at hc
  · simp [he] at hc
    exact lt_of_le_of_ne (le_totalDegree (mem_support_iff.mpr hc)) he

theorem top_nonzero (P : Pol k) (h : 0 < P.totalDegree) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  intro hz
  simpa [hz] using low P h

theorem power_error (P : Pol k) (h : 0 < P.totalDegree) (r : ℕ) (hr : 0 < r) :
    (P ^ r - (homogeneousComponent P.totalDegree P) ^ r).totalDegree < r * P.totalDegree := by
  let U := homogeneousComponent P.totalDegree P
  have hU : U.totalDegree ≤ P.totalDegree :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le
  have hlow : (P-U).totalDegree < P.totalDegree := low P h
  change (P ^ r - U ^ r).totalDegree < _
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · simpa [hz] using hlow
    have aux := ih (by omega)
    rw [show P ^ (r+1) - U ^ (r+1) = (P ^ r - U ^ r) * P + U ^ r * (P-U) by ring,
        Nat.succ_mul]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · exact (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_right aux _)
    · apply (totalDegree_mul _ _).trans_lt
      exact Nat.add_lt_add_of_le_of_lt ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hU)) hlow

theorem cancel_top (P Q : Pol k) (r : ℕ) (c : k)
    (hm : 0 < P.totalDegree) (hr : 0 < r) (hn : Q.totalDegree = r * P.totalDegree)
    (he : homogeneousComponent Q.totalDegree Q = C c * (homogeneousComponent P.totalDegree P)^r) :
    (Q - C c * P^r).totalDegree < Q.totalDegree := by
  have hq : 0 < Q.totalDegree := hn ▸ Nat.mul_pos hr hm
  have h1 := low Q hq
  have h2 := power_error P hm r hr
  let U := homogeneousComponent P.totalDegree P
  let V := homogeneousComponent Q.totalDegree Q
  change V = C c * U^r at he
  have eqn : Q - C c * P^r = (Q - V) - C c * (P^r - U^r) := by rw [he]; ring
  rw [eqn]
  apply (totalDegree_sub _ _).trans_lt (max_lt h1 _)
  apply (totalDegree_mul _ _).trans_lt
  simpa [totalDegree_C, hn] using h2

end ShearDegree

open MvPolynomial
open scoped Matrix

private abbrev ShearA (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private abbrev shearInv {k : Type*} [Field k] (F : Fin 2 → ShearA k) : Prop :=
  ∃ G : Fin 2 → ShearA k,
    (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X

private theorem shear_jac_eq {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ) :
    pderiv 0 P * pderiv 1 (Q-C c*P^n) - pderiv 1 P * pderiv 0 (Q-C c*P^n) =
      pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q := by
  classical
  simp only [map_sub,pderiv_C_mul,pderiv_pow]
  ring

private theorem shear_inv_one_way {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ)
    (inv : shearInv ![P,Q]) : shearInv ![P,Q-C c*P^n] := by
  classical
  obtain ⟨G,hL,hR⟩ := inv
  let U : Fin 2 → ShearA k := ![X 0,X 1+C c*X 0^n]
  let F : Fin 2 → ShearA k := ![P,Q-C c*P^n]
  have right0 : bind₁ G P = X 0 := congrFun hR 0
  have right1 : bind₁ G Q = X 1 := congrFun hR 1
  have undo : (fun j => bind₁ F (U j))=![P,Q] := by
    funext j
    fin_cases j <;> simp [U,F]
  refine ⟨fun i => bind₁ U (G i), ?_, ?_⟩
  · funext i
    change bind₁ F (bind₁ U (G i))=X i
    rw [bind₁_bind₁,undo]
    exact congrFun hL i
  · funext i
    change bind₁ (fun j => bind₁ U (G j)) (F i)=X i
    rw [←bind₁_bind₁]
    fin_cases i <;> simp [F,U,right0,right1]

private theorem shear_inv_iff {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ) :
    shearInv ![P,Q-C c*P^n] ↔ shearInv ![P,Q] := by
  constructor
  · intro inv
    have recover := shear_inv_one_way P (Q-C c*P^n) (-c) n inv
    have restore : Q-C c*P^n-C (-c)*P^n=Q := by rw [map_neg]; ring
    rwa [restore] at recover
  · exact shear_inv_one_way P Q c n

theorem degreeLoweringShear : (by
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
    ∀ P Q : A,
    let m := P.totalDegree
    let n := Q.totalDegree
    0 < m → m ≤ n → 2 < m + n → m ∣ n → IsUnit (J P Q) →
    ∃ c : k, c ≠ 0 ∧
      let Q' := Q - MvPolynomial.C c * P ^ (n / m)
      Q'.totalDegree < n ∧ J P Q' = J P Q ∧ (Inv ![P, Q'] ↔ Inv ![P, Q])) := by
  classical
  intro k _ _ A X J Inv P Q m n hm hmn hsum hdiv hJ
  let r := n / m
  have hnr : n = m * r := (Nat.mul_div_cancel' hdiv).symm
  have hr : 0 < r := Nat.div_pos hmn hm
  let U := MvPolynomial.homogeneousComponent m P
  let V := MvPolynomial.homogeneousComponent n Q
  have hU : U.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hV : V.IsHomogeneous n := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hVm : V.IsHomogeneous (m*r) := hnr ▸ hV
  have nonzero {H : MvPolynomial (Fin 2) k} {d : ℕ} (hh : H.IsHomogeneous d) (hz : H ≠ 0) :
      ShearProof.dehom H ≠ 0 := by
    intro he
    apply hz
    apply ShearProof.dehom_inj_of_isHomogeneous hh (MvPolynomial.isHomogeneous_zero (Fin 2) k d)
    simpa [ShearProof.dehom', ShearProof.dehom] using he
  have hdu := nonzero hU (ShearDegree.top_nonzero P hm)
  have hdv := nonzero hV (ShearDegree.top_nonzero Q (hm.trans_le hmn))
  have he := ShearProof.dehom_differential hm hU hVm (ShearTop.leading_bracket_zero P Q hJ hsum)
  obtain ⟨c,hc,heq⟩ := ShearUnivar.power_of_derivative_relation r hdu hdv he
  have hterm : (MvPolynomial.C c * U^r).IsHomogeneous n := by
    rw [hnr]
    simpa [Nat.mul_comm] using (hU.pow r).C_mul c
  have hcancel : V = MvPolynomial.C c * U^r := by
    apply ShearProof.dehom_inj_of_isHomogeneous hV hterm
    simpa [ShearProof.dehom', ShearProof.dehom] using heq
  exact ⟨c, hc, ShearDegree.cancel_top P Q r c hm hr (hnr.trans (Nat.mul_comm _ _)) hcancel,
    shear_jac_eq P Q c r, shear_inv_iff P Q c r⟩

end FourLayerSupport

namespace FourLayerDegrees

open FourLayerSupport

open MvPolynomial

private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private abbrev E := Fin 2 →₀ ℕ
variable {k : Type*} [Field k] [CharZero k]

private def weight (m n : ℕ) (d : E) := d 0 * m + d 1 * n

private theorem chain (F : Fin 2 → A k) (P : A k) (i : Fin 2) :
    pderiv i (bind₁ F P) =
      pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private theorem deriv_degree (P : A k) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
  change (s + Finsupp.single i 1).degree ≤ P.totalDegree at h
  simp only [map_add, Finsupp.degree_single] at h
  change s.degree ≤ _
  omega

-- This operator removes every monomial whose second exponent equals j.
private noncomputable def cut (j : ℕ) (R : A k) : A k :=
  X 1 * pderiv 1 R - C (j : k) * R

private theorem cut_coeff (j : ℕ) (R : A k) (d : E) :
    (cut j R).coeff d = ((d 1 : k) - (j : k)) * R.coeff d := by
  have he : (X 1 * pderiv 1 R).coeff d = (d 1 : k) * R.coeff d := by
    induction R using MvPolynomial.induction_on' with
    | monomial u c =>
      rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
      split_ifs with h
      · subst_vars; rfl
      · simp
    | add u v hu hv =>
      simp only [map_add, mul_add, MvPolynomial.coeff_add, hu, hv]
  simp only [cut, MvPolynomial.coeff_sub, he, coeff_C_mul, sub_mul]

private theorem cut_mem (j : ℕ) (R : A k) (d : E) :
    d ∈ (cut j R).support ↔ d 1 ≠ j ∧ d ∈ R.support := by
  simp [mem_support_iff, cut_coeff, mul_ne_zero_iff, sub_ne_zero]

private theorem cut_degree (F : Fin 2 → A k) (c : k) (hc : c ≠ 0)
    (hj : pderiv 0 (F 0)*pderiv 1 (F 1)-pderiv 1 (F 0)*pderiv 0 (F 1)=C c)
    (j : ℕ) (R : A k) (hm : 0 < (F 0).totalDegree) :
    (bind₁ F (cut j R)).totalDegree ≤
      (bind₁ F R).totalDegree + ((F 0).totalDegree-1) + (F 1).totalDegree := by
  let S := bind₁ F R
  let B := pderiv 0 (F 0)*pderiv 1 S - pderiv 1 (F 0)*pderiv 0 S
  have eq : B = C c * bind₁ F (pderiv 1 R) := by
    dsimp [B,S]
    rw [chain F R 1, chain F R 0, ←hj]
    ring
  have eq' : bind₁ F (pderiv 1 R) = C c⁻¹ * B := by
    rw [eq, ←mul_assoc, ←map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have hb : B.totalDegree ≤ S.totalDegree + ((F 0).totalDegree-1) := by
    apply (totalDegree_sub ..).trans
    apply max_le
    · have := totalDegree_mul (pderiv 0 (F 0)) (pderiv 1 S)
      have := deriv_degree (F 0) 0
      have := deriv_degree S 1
      omega
    · have := totalDegree_mul (pderiv 1 (F 0)) (pderiv 0 S)
      have := deriv_degree (F 0) 1
      have := deriv_degree S 0
      omega
  simp only [cut,map_sub,map_mul,bind₁_X_right,bind₁_C_right,eq']
  apply (totalDegree_sub ..).trans
  apply max_le
  · have hr := totalDegree_mul (C c⁻¹) B
    have hq := totalDegree_mul (F 1) (C c⁻¹ * B)
    simp only [totalDegree_C,zero_add] at hr
    change _ ≤ S.totalDegree + _ + _
    omega
  · have ht := totalDegree_mul (C (j:k)) S
    simp only [totalDegree_C,zero_add] at ht
    change _ ≤ S.totalDegree + _ + _
    exact ht.trans (by omega)

private theorem term_degree (F : Fin 2 → A k) (d : E) (c : k) (hc : c ≠ 0)
    (hn : ∀ i, F i ≠ 0) :
    (bind₁ F (monomial d c)).totalDegree = weight (F 0).totalDegree (F 1).totalDegree d := by
  classical
  have evalTerm : bind₁ F (monomial d c) = C c * ((F 0)^(d 0) * (F 1)^(d 1)) := by
    change eval₂ C F (monomial d c) = _
    rw [eval₂_monomial, Finsupp.prod_fintype]
    · simp [Fin.prod_univ_two]
    · simp
  have powDeg (p : A k) (hp : p ≠ 0) (a : ℕ) :
      (p ^ a).totalDegree = a * p.totalDegree := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]
  rw [evalTerm, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc)
    (mul_ne_zero (pow_ne_zero _ (hn 0)) (pow_ne_zero _ (hn 1))),
    totalDegree_C,zero_add,totalDegree_mul_of_isDomain (pow_ne_zero _ (hn 0)) (pow_ne_zero _ (hn 1)),
    powDeg _ (hn 0),powDeg _ (hn 1)]
  rfl

private theorem single_top (F : Fin 2 → A k) (R : A k) (d : E) (hd : d ∈ R.support)
    (hn : ∀ i, F i ≠ 0) (w : ℕ) (hw : 0 < w)
    (he : weight (F 0).totalDegree (F 1).totalDegree d = w)
    (hs : ∀ e ∈ R.support, e ≠ d → weight (F 0).totalDegree (F 1).totalDegree e < w) :
    (bind₁ F R).totalDegree = w := by
  classical
  let f (e : E) := bind₁ F (monomial e (R.coeff e))
  have eq : bind₁ F R = f d + ∑ e ∈ R.support.erase d, f e := by
    conv_lhs => rw [R.as_sum, map_sum]
    exact (Finset.add_sum_erase _ _ hd).symm
  have low : (∑ e ∈ R.support.erase d, f e).totalDegree < w := by
    apply lt_of_le_of_lt (totalDegree_finsetSum ..)
    apply (Finset.sup_lt_iff hw).mpr
    intro e hem
    obtain ⟨hne,hsup⟩ := Finset.mem_erase.mp hem
    exact (term_degree F e _ (mem_support_iff.mp hsup) hn).trans_lt (hs e hsup hne)
  have high : (f d).totalDegree = w := (term_degree F d _ (mem_support_iff.mp hd) hn).trans he
  rw [eq,totalDegree_add_eq_left_of_totalDegree_lt (low.trans_eq high.symm),high]

private theorem separated {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hn : n < 2*m)
    {d e : E} (he : weight m n d = weight m n e) (hd : d 1 < e 1) :
    d 1 + 2 ≤ e 1 := by
  by_contra! h
  have hj : e 1 = d 1 + 1 := by omega
  simp only [weight,hj,Nat.add_mul,one_mul] at he
  have div : (m:ℤ) ∣ (n:ℤ) := by
    refine ⟨(d 0 : ℤ) - (e 0 : ℤ), ?_⟩
    zify at he
    nlinarith
  have hdiv : m ∣ n := by exact_mod_cast div
  obtain ⟨a,ha⟩ := hdiv
  rcases a with _|a
  · simp_all
  rcases a with _|a
  · simp_all
  nlinarith [Nat.zero_le (m*a)]

-- Each cut removes the least second exponent on the highest weight line.
-- The next exponent is at least two greater, but the image degree grows by less than 2n.
private theorem no_short_image (F : Fin 2 → A k) (c : k) (hc : c ≠ 0)
    (hj : pderiv 0 (F 0)*pderiv 1 (F 1)-pderiv 1 (F 0)*pderiv 0 (F 1)=C c)
    (m n : ℕ) (h0 : (F 0).totalDegree=m) (h1 : (F 1).totalDegree=n)
    (hm : 2 ≤ m) (hlt : m<n) (hn : n<2*m) (w : ℕ) (hw : 2 ≤ w)
    (R : A k) (t : ℕ)
    (hmax : ∀ e ∈ R.support, weight m n e ≤ w)
    (hex : ∃ e ∈ R.support, weight m n e = w)
    (hmin : ∀ e ∈ R.support, weight m n e = w → 2*t ≤ e 1)
    (hdeg : (bind₁ F R).totalDegree ≤ 1+t*(2*n-2)) : False := by
  classical
  let T := R.support.filter fun e => weight m n e = w
  obtain ⟨v,hv,hvmin⟩ := Finset.exists_min_image T (fun e => e 1)
    (by obtain ⟨e,hs,he⟩ := hex; exact ⟨e,Finset.mem_filter.mpr ⟨hs,he⟩⟩)
  obtain ⟨hvs,hvw⟩ := Finset.mem_filter.mp hv
  have id_of (e : E) (he : weight m n e = w) (h : e 1 = v 1) : e = v := by
    have eq := he.trans hvw.symm
    simp only [weight,h,Nat.add_left_inj] at eq
    have eq0 : e 0 = v 0 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) eq
    ext i; fin_cases i <;> assumption
  by_cases han : ∃ e ∈ T, e ≠ v
  · obtain ⟨e,he,hev⟩ := han
    obtain ⟨hes,hew⟩ := Finset.mem_filter.mp he
    let S := cut (v 1) R
    have sub : S.support ⊆ R.support := fun d hd => ((cut_mem _ _ _).mp hd).2
    have loss : S.support ⊂ R.support := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
      intro eq
      have bad : v ∈ S.support := eq ▸ hvs
      exact ((cut_mem _ _ _).mp bad).1 rfl⟩
    apply no_short_image F c hc hj m n h0 h1 hm hlt hn w hw S (t+1)
    · exact fun x hx => hmax x (sub hx)
    · exact ⟨e,(cut_mem _ _ _).mpr ⟨fun h => hev (id_of e hew h),hes⟩,hew⟩
    · intro d hd hdw
      have dst := (cut_mem _ _ _).mp hd
      have ge := hvmin d (Finset.mem_filter.mpr ⟨dst.2,hdw⟩)
      have gap := separated (by omega : 0 < m) hlt hn (hvw.trans hdw.symm)
        (lt_of_le_of_ne ge dst.1.symm)
      have := hmin v hvs hvw
      omega
    · have bd := cut_degree F c hc hj (v 1) R (by omega)
      rw [h0,h1] at bd
      change (bind₁ F (cut (v 1) R)).totalDegree ≤ _
      rw [Nat.add_mul,one_mul]
      omega
  · have hnz (i : Fin 2) : F i ≠ 0 := by
      intro eq; have hz := congrArg totalDegree eq
      simp only [totalDegree_zero] at hz
      fin_cases i
      · change (F 0).totalDegree = 0 at hz
        omega
      · change (F 1).totalDegree = 0 at hz
        omega
    have top := single_top F R v hvs hnz w (by omega) (by rwa [h0,h1]) (by
      intro e hem ne; rw [h0,h1]
      exact lt_of_le_of_ne (hmax _ hem) (fun he => han ⟨e,Finset.mem_filter.mpr ⟨hem,he⟩,ne⟩))
    have bound := Nat.mul_le_mul_right n (hmin v hvs hvw)
    simp only [weight] at hvw
    rw [top] at hdeg
    rcases t with _|s
    · simp only [Nat.zero_mul,Nat.add_zero] at hdeg
      omega
    have pred : 2*n-2+2=2*n := by omega
    have expand := congrArg (fun z : ℕ => (s+1)*z) pred
    simp only [Nat.mul_add] at expand
    nlinarith [Nat.zero_le (v 0 * m)]
termination_by R.support.card
decreasing_by exact Finset.card_lt_card loss

theorem degree_gap (F : Fin 2 → MvPolynomial (Fin 2) k) (R : MvPolynomial (Fin 2) k)
    (hj : IsUnit (pderiv 0 (F 0)*pderiv 1 (F 1)-pderiv 1 (F 0)*pderiv 0 (F 1)))
    (hR : (bind₁ F R).totalDegree = 1) (hm : 2 ≤ (F 0).totalDegree)
    (hlt : (F 0).totalDegree < (F 1).totalDegree) :
    2*(F 0).totalDegree ≤ (F 1).totalDegree := by
  classical
  by_contra! hn
  obtain ⟨c,hc,hj⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  let m := (F 0).totalDegree
  let n := (F 1).totalDegree
  have hr : R ≠ 0 := by rintro rfl; simp at hR
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image R.support (weight m n) (support_nonempty.mpr hr)
  have high : 2 ≤ weight m n d := by
    by_contra! low
    have eq : R = C (constantCoeff R) := by
      ext e
      by_cases hz : e=0
      · subst e; simp [constantCoeff_eq]
      rw [coeff_C_of_ne_zero hz]
      by_contra h
      have hle := hmax e (mem_support_iff.mpr h)
      have z : e 0 = 0 ∧ e 1 = 0 := by
        dsimp [weight,m,n] at hle low
        constructor
        · by_contra! ne
          have := Nat.mul_le_mul_right (F 0).totalDegree (by omega : 1≤e 0)
          simp only [one_mul] at this
          omega
        · by_contra! ne
          have := Nat.mul_le_mul_right (F 1).totalDegree (by omega : 1≤e 1)
          simp only [one_mul] at this
          omega
      apply hz
      ext i
      fin_cases i
      · exact z.1
      · exact z.2
    rw [eq,bind₁_C_right,totalDegree_C] at hR
    omega
  exact no_short_image F c hc.ne_zero hj m n rfl rfl hm hlt hn _ high R 0 hmax
    ⟨d,hd,rfl⟩ (by simp) (by simp [hR])

private noncomputable abbrev J (P Q : A k) := pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q
private noncomputable abbrev row (a b : k) (F : Fin 2 → A k) := C a*F 0+C b*F 1

open PlaneCoordinate (Inv comp)

private theorem swap (P Q : A k) (h : Inv ![P,Q]) : Inv ![Q,P] := by
  let T : Fin 2 → A k := ![X 1,X 0]
  have twice : comp T T = X := by funext i; fin_cases i <;> simp [comp,T]
  have eq : comp ![P,Q] T = ![Q,P] := by funext i; fin_cases i <;> simp [comp,T]
  exact eq ▸ PlaneCoordinate.inv_comp h (show Inv T from ⟨T,twice,twice⟩)

private theorem ordered (P Q : A k) (h : Inv ![P,Q]) (hj : IsUnit (J P Q)) (hM : 2≤P.totalDegree)
    (hlt : P.totalDegree < Q.totalDegree) : 2*P.totalDegree ≤ Q.totalDegree := by
  obtain ⟨G,hG,_⟩ := h
  exact degree_gap ![P,Q] (G 0) hj
    (by rw [show bind₁ ![P,Q] (G 0) = X 0 from congrFun hG 0]; simp) hM hlt

private theorem small_row (F : Fin 2 → A k) (h : ℕ) (hp : 0<h)
    (hi : Inv F) (hj : J (F 0) (F 1)=1) (hb : ∀ i, (F i).totalDegree ≤ 1+4*h) :
    ∃ a b : k, (a≠0 ∨ b≠0) ∧ (row a b F).totalDegree < 1+2*h := by
  classical
  have hpair : Inv ![F 0,F 1] := by
    rwa [show (![F 0,F 1] : Fin 2 → A k) = F by funext i; fin_cases i <;> rfl]
  have unit : IsUnit (J (F 0) (F 1)) := hj ▸ isUnit_one
  have negJ (P Q : A k) : J Q P = -J P Q := by unfold J; ring
  have u' : IsUnit (J (F 1) (F 0)) := (negJ ..) ▸ unit.neg
  have bound (P Q : A k) (H : Inv ![P,Q]) (u : IsUnit (J P Q))
      (lt : P.totalDegree < Q.totalDegree) (le : Q.totalDegree ≤ 1+4*h) :
      P.totalDegree < 1+2*h := by
    by_contra! hard
    have := ordered P Q H u (by omega) lt
    omega
  by_cases low : (F 0).totalDegree < 1+2*h
  · exact ⟨1,0,Or.inl one_ne_zero,by simpa [row] using low⟩
  rcases lt_trichotomy (F 0).totalDegree (F 1).totalDegree with lt | eq | gt
  · exact (low (bound _ _ hpair unit lt (hb 1))).elim
  · obtain ⟨c,_,lo,jac,inv⟩ := degreeLoweringShear k (F 0) (F 1)
      (by omega) eq.le (by omega) (eq ▸ dvd_refl _) unit
    have dv : (F 1).totalDegree / (F 0).totalDegree = 1 := by rw [←eq]; apply Nat.div_self; omega
    simp only [dv,pow_one] at lo jac inv
    let Q := F 1-C c*F 0
    have jQ : J (F 0) Q=J (F 0) (F 1) := jac
    have jQ' : IsUnit (J Q (F 0)) := (negJ ..) ▸ ((jQ ▸ unit).neg)
    have hQ := bound Q (F 0) (swap _ _ (inv.mpr hpair)) jQ' (lo.trans_eq eq.symm) (hb 0)
    refine ⟨-c,1,Or.inr one_ne_zero,?_⟩
    have er : row (-c) 1 F=Q := by simp [row,Q]; ring
    rwa [er]
  · exact ⟨0,1,Or.inr one_ne_zero,by simpa [row] using bound _ _ (swap _ _ hpair) u' gt (hb 0)⟩

private noncomputable abbrev layers (U V W Z : Fin 2 → A k) :=
  fun i => X i+U i+V i+W i+Z i

private theorem necessary (h : ℕ) (U V W Z : Fin 2 → A k) (hp : 0<h)
    (prof : ∀ i, (U i).IsHomogeneous (1+h) ∧ (V i).IsHomogeneous (1+2*h) ∧
      (W i).IsHomogeneous (1+3*h) ∧ (Z i).IsHomogeneous (1+4*h))
    (hi : Inv (layers U V W Z)) (hj : J (layers U V W Z 0) (layers U V W Z 1)=1) :
    ∃ a b : k, (a≠0 ∨ b≠0) ∧ row a b V=0 ∧ row a b W=0 ∧ row a b Z=0 := by
  let F := layers U V W Z
  have hb (i : Fin 2) : (F i).totalDegree ≤ 1+4*h := by
    obtain ⟨u,v,w,z⟩ := prof i
    have hu := u.totalDegree_le
    have hv := v.totalDegree_le
    have hw := w.totalDegree_le
    have hz := z.totalDegree_le
    dsimp [F,layers]
    repeat' apply (totalDegree_add ..).trans (max_le _ _)
    all_goals first | simp | omega
  obtain ⟨a,b,hab,hd⟩ := small_row F h hp hi hj hb
  refine ⟨a,b,hab,?_⟩
  have hom (G : Fin 2 → A k) (n : ℕ) (hh : ∀ i,(G i).IsHomogeneous n) :
      (row a b G).IsHomogeneous n := ((hh 0).C_mul a).add ((hh 1).C_mul b)
  have ex : row a b F = row a b X+row a b U+row a b V+row a b W+row a b Z := by
    dsimp [row,F,layers]; ring
  have extC (n : ℕ) (hn : 1+2*h ≤ n) := homogeneousComponent_eq_zero
    (φ := row a b F) n (hd.trans_le hn)
  have parts (n : ℕ) (hn : 1+2*h ≤ n) := extC n hn
  simp only [ex,map_add,homogeneousComponent_of_mem (hom X 1 (isHomogeneous_X k)),
    homogeneousComponent_of_mem (hom U _ (fun i => (prof i).1)),
    homogeneousComponent_of_mem (hom V _ (fun i => (prof i).2.1)),
    homogeneousComponent_of_mem (hom W _ (fun i => (prof i).2.2.1)),
    homogeneousComponent_of_mem (hom Z _ (fun i => (prof i).2.2.2))] at parts
  refine ⟨?_,?_,?_⟩
  · simpa [hp.ne',show 2*h≠h by omega,show 1+2*h≠1 by omega,show 1+2*h≠1+h by omega,
      show 1+2*h≠1+3*h by omega,show 1+2*h≠1+4*h by omega] using parts (1+2*h) le_rfl
  · simpa [hp.ne',show 3*h≠h by omega,show 1+3*h≠1 by omega,show 1+3*h≠1+h by omega,show 1+3*h≠1+2*h by omega,
      show 1+3*h≠1+4*h by omega] using parts (1+3*h) (by omega)
  · simpa [hp.ne',show 4*h≠h by omega,show 1+4*h≠1 by omega,show 1+4*h≠1+h by omega,show 1+4*h≠1+2*h by omega,
      show 1+4*h≠1+3*h by omega] using parts (1+4*h) (by omega)

-- Every distinct root contributes one to the difference of the two root multisets.
private theorem one_root [IsAlgClosed k] (f : Polynomial k)
    (hcrit : ∀ a, f.derivative.IsRoot a → f.IsRoot a) :
    ∃ a : k, f = Polynomial.C f.leadingCoeff * (Polynomial.X - Polynomial.C a)^f.natDegree := by
  classical
  by_cases h : f.natDegree=0
  · exact ⟨0,by simpa [h,Polynomial.leadingCoeff] using Polynomial.eq_C_of_natDegree_eq_zero h⟩
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have diff (a : k) (ha : a ∈ f.roots) :
      f.derivative.roots.count a = f.roots.count a - 1 := by
    simp only [Polynomial.count_roots]
    exact Polynomial.derivative_rootMultiplicity_of_root (Polynomial.isRoot_of_mem_roots ha)
  have le : f.derivative.roots ≤ f.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a ∈ f.derivative.roots
    · rw [diff a ((Polynomial.mem_roots hf).mpr (hcrit a (Polynomial.isRoot_of_mem_roots ha)))]
      omega
    · simp [Multiset.count_eq_zero_of_notMem ha]
  have card : (f.roots-f.derivative.roots).card=1 := by
    rw [Multiset.card_sub le,←(IsAlgClosed.splits f).natDegree_eq_card_roots,
      ←(IsAlgClosed.splits f.derivative).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    omega
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp card
  have hs : f.roots=Multiset.replicate f.roots.card a := by
    apply Multiset.eq_replicate_card.mpr
    intro b hb
    have bp : 0 < f.roots.count b := Multiset.count_pos.mpr hb
    have hd := diff b hb
    have mem : b ∈ f.roots-f.derivative.roots := Multiset.mem_sub.mpr (by omega)
    simpa [ha] using mem
  refine ⟨a,?_⟩
  calc
    f = _ := (IsAlgClosed.splits f).eq_prod_roots
    _ = _ := by conv_lhs => rw [hs]
                simp [(IsAlgClosed.splits f).natDegree_eq_card_roots]

private noncomputable abbrev chart (H : A k) := ShearProof.dehom' H

private theorem chart_at (H : A k) (t : k) :
    (chart H).eval t = eval ![t,1] H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [chart,ShearProof.dehom']
  | add p q hp hq => simpa [chart,ShearProof.dehom'] using congrArg₂ (·+·) hp hq
  | mul_X p i hp => fin_cases i <;> simp_all [chart,ShearProof.dehom']

private theorem chart_deriv (H : A k) :
    (chart H).derivative = chart (pderiv 0 H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [chart,ShearProof.dehom']
  | add p q hp hq => simp only [map_add, hp, hq, chart, ShearProof.dehom'] at *
  | mul_X p i hp => fin_cases i <;>
      simp [chart,ShearProof.dehom',Polynomial.derivative_mul] at * <;> simp [hp] <;> ring

private theorem chart_bound (H : A k) : (chart H).natDegree ≤ H.totalDegree := by
  classical
  change (ShearProof.dehom' H).natDegree ≤ _
  conv_lhs => rw [H.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e hem
  change (eval₂ Polynomial.C (![Polynomial.X,1] : Fin 2 → Polynomial k) (monomial e _)).natDegree ≤ _
  rw [eval₂_monomial, Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      one_pow,mul_one]
    have he := (monomial_le_degreeOf (0 : Fin 2) hem).trans (degreeOf_le_totalDegree H 0)
    exact (Polynomial.natDegree_C_mul_le ..).trans (by simpa using he)
  · simp

private theorem chart_form [IsAlgClosed k] (H Q : A k) (d : ℕ) (hd : 2 ≤ d)
    (hom : H.IsHomogeneous d) (hj : IsUnit (J Q (X 1+H))) :
    ∃ a c : k, ∃ m n : ℕ, m+n=d ∧ H=C c*(X 0-C a*X 1)^m*X 1^n := by
  let f := chart H
  have cr (t : k) (ht : f.derivative.IsRoot t) : f.IsRoot t := by
    by_contra fail
    let v : Fin 2 → k := ![t,1]
    have dx : eval v (pderiv 0 H) = 0 := by
      change (chart H).derivative.eval t = 0 at ht
      rwa [chart_deriv,chart_at] at ht
    have val : eval v H ≠ 0 := by simpa [Polynomial.IsRoot,f,chart_at,v] using fail
    have euler := congrArg (eval v) hom.sum_X_mul_pderiv
    have dy : eval v (pderiv 1 H)=(d:k)*eval v H := by
      simpa [Fin.sum_univ_two,dx,v,nsmul_eq_mul] using euler
    have dy0 : eval v (pderiv 1 H) ≠ 0 := dy ▸ mul_ne_zero (by exact_mod_cast (by omega : d≠0)) val
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(eval v (pderiv 1 H))⁻¹) (by omega : 0 < d-1)
    have ux := (hom.pderiv (i:=0)).eval_smul s v
    have uy := (hom.pderiv (i:=1)).eval_smul s v
    rw [dx,mul_zero] at ux
    rw [hs,neg_mul,inv_mul_cancel₀ dy0] at uy
    have absurd := hj.map (eval (s • v))
    simpa [J,ux,uy] using absurd
  obtain ⟨a,eq⟩ := one_root f cr
  have le := (chart_bound H).trans hom.totalDegree_le
  change f.natDegree ≤ d at le
  refine ⟨a,f.leadingCoeff,f.natDegree,d-f.natDegree,by omega,?_⟩
  apply ShearProof.dehom_inj_of_isHomogeneous hom
  · have hlin := (isHomogeneous_X k (0 : Fin 2)).sub ((isHomogeneous_X k 1).C_mul a)
    have hh := ((hlin.pow f.natDegree).C_mul f.leadingCoeff).mul
      ((isHomogeneous_X k 1).pow (d-f.natDegree))
    simpa [Nat.add_sub_of_le le] using hh
  · simpa [ShearProof.dehom',chart,f] using eq

private noncomputable abbrev expPair (a b : ℕ) : E :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem euler_coeff (P : A k) (i : Fin 2) (s : E) :
    (X i * pderiv i P).coeff s = (s i : k) * P.coeff s := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst_vars; rfl
    · simp
  | add p q hp hq => simp only [map_add,mul_add,MvPolynomial.coeff_add,hp,hq]

-- The coefficient recurrence generalizes the diagonal case in ThreeLayerInverse.
private theorem no_mixed (P : A k) (c z : k) (m n : ℕ) (hc : c ≠ 0) (hz : z ≠ 0) :
    J P (X 1 + C c*X 0^(m+1)*X 1^(n+1)) ≠ C z := by
  classical
  intro hj
  let D : A k := C ((n:k)+1)*(X 0*pderiv 0 P) - C ((m:k)+1)*(X 1*pderiv 1 P)
  have mon : (monomial (expPair m n) c : A k)=C c*(X 0^m * X 1^n) := by
    rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul,C_mul_monomial,mul_one]
  have eq : pderiv 0 P + monomial (expPair m n) c * D = C z := by
    rw [mon]
    dsimp [D,J] at *
    simp [pderiv_pow,pderiv_X,Pi.single_apply] at hj
    simp only [pow_succ] at hj
    simp only [map_add,map_natCast,map_one]
    linear_combination hj
  let e (j : ℕ) := expPair (j*(m+1)+1) (j*n)
  have nz (j : ℕ) : P.coeff (e j) ≠ 0 := by
    induction j with
    | zero =>
      have h := congrArg (constantCoeff (σ:=Fin 2) (R:=k)) eq
      simp [D] at h
      change (pderiv 0 P).coeff 0=z at h
      rw [coeff_pderiv] at h
      simpa [e,expPair] using h.trans_ne hz
    | succ j ih =>
      let t := expPair ((j+1)*(m+1)) ((j+1)*n)
      have ht : t=expPair m n+e j := by
        ext i; fin_cases i <;> simp [t,e,expPair] <;> ring
      have ht0 : t ≠ 0 := by
        intro ht
        have h := DFunLike.congr_fun ht (0 : Fin 2)
        simp [t,expPair] at h
      have hte : t+Finsupp.single 0 1=e (j+1) := by
        ext i; fin_cases i <;> simp [t,e,expPair]
      have h := congrArg (fun f : A k => f.coeff t) eq
      change (pderiv 0 P + monomial (expPair m n) c * D).coeff t = (C z).coeff t at h
      rw [MvPolynomial.coeff_add,coeff_pderiv,hte,coeff_C_of_ne_zero ht0,ht,coeff_monomial_mul] at h
      intro fail
      rw [fail,zero_mul,zero_add] at h
      have de : D.coeff (e j) = (((j*(m+1)+n+1 : ℕ):k))*P.coeff (e j) := by
        simp only [D,MvPolynomial.coeff_sub,coeff_C_mul,euler_coeff]
        have hx : e j 0=j*(m+1)+1 := by simp [e,expPair]
        have hy : e j 1=j*n := by simp [e,expPair]
        rw [hx,hy]
        push_cast
        ring
      rw [de] at h
      exact (mul_ne_zero hc (mul_ne_zero (by exact_mod_cast (by omega : j*(m+1)+n+1 ≠ 0)) ih)) h
  have h := monomial_le_degreeOf (0 : Fin 2) (mem_support_iff.mpr (nz (P.degreeOf 0)))
  simp [e,expPair] at h
  nlinarith [Nat.zero_le (P.degreeOf 0*m)]

private theorem restore_left (S T F : Fin 2 → A k) (hst : comp S T = X) (hts : comp T S = X)
    (hi : Inv (comp S F)) : Inv F := by
  have h := PlaneCoordinate.inv_comp (show Inv T from ⟨S,hts,hst⟩) hi
  rwa [←PlaneCoordinate.comp_assoc,hts,PlaneCoordinate.id_comp] at h

private theorem unit_comp (S F : Fin 2 → A k) (hs : IsUnit (PlaneCoordinate.detJ S))
    (hf : IsUnit (PlaneCoordinate.detJ F)) : IsUnit (PlaneCoordinate.detJ (comp S F)) := by
  rw [PlaneCoordinate.det_comp]
  exact hs.mul (hf.map _)

private theorem mate (P G : A k) (hu : IsUnit (J P G))
    (hi : Inv ![X 0,G]) : Inv ![P,G] := by
  have negJ : J G P = -J P G := by dsimp [J]; ring
  have hGP : IsUnit (J G P) := negJ ▸ hu.neg
  exact swap _ _ (coordinateComponent k G P (X 0)
    (swap _ _ hi) hGP)

private theorem mono_pair (P : A k) (c : k) (m n : ℕ)
    (hu : IsUnit (J P (X 1+C c*X 0^m*X 1^n))) :
    Inv ![P,X 1+C c*X 0^m*X 1^n] := by
  by_cases hc : c=0
  · subst c
    simp only [map_zero,zero_mul,add_zero] at hu ⊢
    apply mate _ _ hu
    apply PlaneCoordinate.tri_inv PlaneCoordinate.fix_independent
    simp
  rcases n with _|n
  · simp only [pow_zero,mul_one] at hu ⊢
    apply mate _ _ hu
    apply PlaneCoordinate.tri_inv PlaneCoordinate.fix_independent
    simp [pderiv_pow,pderiv_X,Pi.single_apply]
  rcases m with _|m
  · simp only [pow_zero,mul_one] at hu ⊢
    apply mate _ _ hu
    apply PlaneCoordinate.tri_inv PlaneCoordinate.fix_independent
    have dx : pderiv 0 (X 1+C c*X 1^(n+1) : A k)=0 := by
      simp [pderiv_pow,pderiv_X,Pi.single_apply]
    unfold J at hu
    rw [dx,mul_zero,sub_zero] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨z,hz,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact (no_mixed P c z m n hc hz.ne_zero he).elim

private noncomputable abbrev shift (a : k) : Fin 2 → A k := ![X 0+C a*X 1,X 1]

private theorem shift_cancel (a : k) : comp (shift a) (shift (-a))=X := by
  funext i; fin_cases i <;> simp [comp,shift] <;> ring

private theorem one_layer_closed [IsAlgClosed k] (P H : A k) (d : ℕ) (hd : 2 ≤ d)
    (hh : H.IsHomogeneous d) (hu : IsUnit (J P (X 1+H))) : Inv ![P,X 1+H] := by
  obtain ⟨a,c,m,n,_,he⟩ := chart_form H P d hd hh hu
  apply restore_left (shift a) (shift (-a)) _ (shift_cancel a) (by simpa using shift_cancel (-a))
  have eq : comp (shift a) ![P,X 1+H] =
      ![bind₁ (shift a) P, X 1+C c*X 0^m*X 1^n] := by
    funext i; fin_cases i
    · rfl
    · simp [comp,shift,he]
  rw [eq]
  apply mono_pair
  have u := unit_comp (shift a) ![P,X 1+H]
    (by simp [PlaneCoordinate.detJ,shift,pderiv_X,Pi.single_apply]) hu
  rw [eq] at u
  exact u

private theorem one_layer (P H : A k) (d : ℕ) (hd : 2 ≤ d) (hh : H.IsHomogeneous d)
    (hu : IsUnit (J P (X 1+H))) : Inv ![P,X 1+H] := by
  let K := AlgebraicClosure k
  let f := algebraMap k K
  apply (Conjectures.PlanarJacobian.InverseDescent k K f ![P,X 1+H]).mpr
  have eq : (fun i => MvPolynomial.map f ((![P,X 1+H] : Fin 2 → A k) i)) =
      ![MvPolynomial.map f P,X 1+MvPolynomial.map f H] := by funext i; fin_cases i <;> simp
  rw [eq]
  apply one_layer_closed _ _ d hd (hh.map f)
  have image := hu.map (MvPolynomial.map f)
  simpa only [J,pderiv_map,←map_X f (1 : Fin 2),←map_add,←map_mul,←map_sub] using image

private noncomputable abbrev lin (p q a b : k) : Fin 2 → A k :=
  ![row p q X,row a b X]

private theorem lin_cancel (p q a b : k) (he : p*b-q*a=1) :
    comp (lin p q a b) (lin b (-q) (-a) p) = X := by
  have eq := congrArg (C : k →+* A k) he
  simp only [map_sub,map_mul,map_one] at eq
  funext i
  fin_cases i
  · simp [comp,lin,row]; linear_combination X 0*eq
  · simp [comp,lin,row]; linear_combination X 1*eq

private theorem lin_unit (p q a b : k) (he : p*b-q*a=1) :
    IsUnit (PlaneCoordinate.detJ (lin p q a b)) := by
  have eq : PlaneCoordinate.detJ (lin p q a b) = 1 := by
    simpa [PlaneCoordinate.detJ,lin,row,pderiv_X,Pi.single_apply] using
      congrArg (C : k →+* A k) he
  exact eq ▸ isUnit_one

private theorem sufficient (h : ℕ) (U V W Z : Fin 2 → A k) (hp : 0<h)
    (hh : ∀ i,(U i).IsHomogeneous (1+h))
    (hj : J (layers U V W Z 0) (layers U V W Z 1)=1)
    (a b : k) (hab : a≠0 ∨ b≠0) (hv : row a b V=0) (hw : row a b W=0) (hz : row a b Z=0) :
    Inv (layers U V W Z) := by
  obtain ⟨p,q,he⟩ : ∃ p q : k, p*b-q*a=1 := by
    rcases hab with ha | hb
    · exact ⟨0,-a⁻¹,by simp [ha]⟩
    · exact ⟨b⁻¹,0,by simp [hb]⟩
  let F := layers U V W Z
  let S := lin p q a b
  let T := lin b (-q) (-a) p
  have detT : b*p-(-q)*(-a)=1 := by linear_combination he
  have st : comp S T=X := lin_cancel _ _ _ _ he
  have ts : comp T S=X := by simpa [T,S] using lin_cancel _ _ _ _ detT
  have us := lin_unit p q a b he
  have ut := lin_unit b (-q) (-a) p detT
  have uf : IsUnit (PlaneCoordinate.detJ F) := by
    change IsUnit (J (layers U V W Z 0) (layers U V W Z 1))
    rw [hj]
    exact isUnit_one
  let H := bind₁ T (row a b U)
  let P := comp T (comp F S) 0
  have hlin : ∀ i,(T i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact ((isHomogeneous_X k 0).C_mul b).add ((isHomogeneous_X k 1).C_mul (-q))
    · exact ((isHomogeneous_X k 0).C_mul (-a)).add ((isHomogeneous_X k 1).C_mul p)
  have hom := (((hh 0).C_mul a).add ((hh 1).C_mul b)).aeval T hlin
  have homog : H.IsHomogeneous (1+h) := by simpa only [one_mul,aeval_eq_bind₁] using hom
  have rF : row a b F = row a b X+row a b U := by
    calc
      _ = row a b X + row a b U + row a b V + row a b W + row a b Z := by dsimp [F,layers,row]; ring
      _ = _ := by rw [hv,hw,hz]; simp
  have eq : comp T (comp F S)=![P,X 1+H] := by
    funext i; fin_cases i
    · rfl
    · have first : comp F S 1 = row a b F := by simp [comp,S,lin,row]
      change bind₁ T (comp F S 1) = X 1+H
      rw [first,rF,map_add]
      exact congrArg (·+H) (congrFun ts 1)
  have u := unit_comp T (comp F S) ut (unit_comp F S uf us)
  rw [eq] at u
  have normInv : Inv (comp T (comp F S)) := eq ▸ one_layer P H (1+h) (by omega) homog u
  have hFS := restore_left T S (comp F S) ts st normInv
  have back := PlaneCoordinate.inv_comp hFS (show Inv T from ⟨S,ts,st⟩)
  rwa [PlaneCoordinate.comp_assoc,st,PlaneCoordinate.comp_id] at back

end FourLayerDegrees

theorem Conjectures.PlanarJacobian.FourLayerInverseDirectionCriterion : (by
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
    ∀ (h : ℕ) (U V W Z : Fin 2 → A), 0 < h →
    (∀ i, (U i).IsHomogeneous (1+h) ∧ (V i).IsHomogeneous (1+2*h) ∧
      (W i).IsHomogeneous (1+3*h) ∧ (Z i).IsHomogeneous (1+4*h)) →
    let F : Fin 2 → A := fun i => X i + U i + V i + W i + Z i
    J (F 0) (F 1) = 1 →
    (Inv F ↔ ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧
      MvPolynomial.C a * V 0 + MvPolynomial.C b * V 1 = 0 ∧
      MvPolynomial.C a * W 0 + MvPolynomial.C b * W 1 = 0 ∧
      MvPolynomial.C a * Z 0 + MvPolynomial.C b * Z 1 = 0)) := by
  classical
  intro k _ _
  dsimp only
  intro h U V W Z hp prof hj
  constructor
  · exact fun hi => FourLayerDegrees.necessary h U V W Z hp prof hi hj
  · rintro ⟨a,b,hab,hv,hw,hz⟩
    exact FourLayerDegrees.sufficient h U V W Z hp (fun i => (prof i).1) hj a b hab hv hw hz


