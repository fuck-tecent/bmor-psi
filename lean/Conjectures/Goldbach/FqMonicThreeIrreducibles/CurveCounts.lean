import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveJets
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Irreducible

namespace GoldbachDesk.Hayes

open scoped BigOperators

/-- Eight spare columns suffice for the strict inequality in the rectangular kernel. -/
theorem stepanovRectangleDimension {d m J : ℕ} (hd : 1 ≤ d) (hm : 4 ≤ m) (hJ : J = d*m) :
    (∑ r : Fin J, d*((J^2+d+2*d*r.val)+(m+8+d)+1)) < (d*J^2)*(d*(m+8)) := by
  have hmJ : m ≤ J := by simpa only [hJ, one_mul] using Nat.mul_le_mul_right m hd
  have hJpos : 0 < J := by omega
  have hJDJ : J ≤ d*J := by simpa only [one_mul] using Nat.mul_le_mul_right J hd
  have hdDJ : d ≤ d*J := by
    simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ J by omega)
  have hslack : m+2*d+9+2*d*J < 8*(d*J) := by
    rw [Nat.mul_assoc 2 d J]
    omega
  calc
    _ ≤ ∑ _r : Fin J, d*(J^2+(m+2*d+9+2*d*J)) := by
      apply Finset.sum_le_sum
      intro r _
      apply Nat.mul_le_mul_left
      have h := Nat.mul_le_mul_left (2*d) (Nat.le_of_lt r.isLt)
      omega
    _ = J*(d*(J^2+(m+2*d+9+2*d*J))) := by simp
    _ < J*(d*(J^2+8*(d*J))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hslack _) hd) hJpos
    _ = (d*J^2)*(d*(m+8)) := by rw [hJ]; ring

/-- Divide the auxiliary-polynomial count using J>0, keeping the main term exactly Q. -/
theorem stepanovRectangleNormalize {d Q s m J N : ℕ} (hJ : J = d*m) (hJpos : 0 < J)
    (hJs : J ≤ s) (hQ : Q ≤ 32*d*s*J)
    (hN : J*N ≤ d*((J^2+d)+Q*(m+8+d))+J*(d*(d-1)*d)) :
    N ≤ Q+(d+d^2+d^3+32*d^2*(8+d))*s := by
  have hs : 1 ≤ s := by omega
  have hone : 1 ≤ J*s := Nat.mul_pos hJpos hs
  have hD : d*(J^2+d) ≤ J*(d*s+d^2*s) := by
    calc
      _ = J*(d*J)+d^2 := by ring
      _ ≤ J*(d*s)+d^2*(J*s) := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left J (Nat.mul_le_mul_left d hJs)
        · simpa only [mul_one] using Nat.mul_le_mul_left (d^2) hone
      _ = _ := by ring
  have hFrob : d*Q*(8+d) ≤ J*(32*d^2*(8+d)*s) := by
    calc
      _ ≤ d*(32*d*s*J)*(8+d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      _ = _ := by ring
  have hSing : J*(d*(d-1)*d) ≤ J*(d^3*s) := by
    apply Nat.mul_le_mul_left
    calc
      _ ≤ d*d*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = d^3 := by ring
      _ ≤ d^3*s := by simpa only [mul_one] using Nat.mul_le_mul_left (d^3) hs
  apply Nat.le_of_mul_le_mul_left (c := J) _ hJpos
  calc
    J*N ≤ d*((J^2+d)+Q*(m+8+d))+J*(d*(d-1)*d) := hN
    _ = J*Q+d*(J^2+d)+d*Q*(8+d)+J*(d*(d-1)*d) := by rw [hJ]; ring
    _ ≤ J*Q+J*(d*s+d^2*s)+J*(32*d^2*(8+d)*s)+J*(d^3*s) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hD _) hFrob) hSing
    _ = _ := by ring

/-- Choose m=floor(sqrt(Q)/(4*d²)), J=d*m, A=J² and B=m+8. -/
theorem stepanovRectangleParameters (d Q : ℕ) (hd : 1 ≤ d) (hQ : 16*d^2 ≤ Nat.sqrt Q) :
    ∃ A B J : ℕ, 0 < J ∧ J ≤ Q ∧ d*(A+d) < Q ∧
      (∑ r : Fin J, d*((A+d+2*d*r.val)+(B+d)+1)) < (d*A)*(d*B) ∧
      ∀ N : ℕ, J*N ≤ d*((A+d)+Q*(B+d))+J*(d*(d-1)*d) →
        N ≤ Q+(d+d^2+d^3+32*d^2*(8+d))*Nat.sqrt Q := by
  let s := Nat.sqrt Q
  let m := s/(4*d^2)
  let J := d*m
  have hpos : 0 < 4*d^2 := Nat.mul_pos (by decide) (pow_pos hd _)
  have hm4 : 4 ≤ m := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    calc
      4*(4*d^2) = 16*d^2 := by ring
      _ ≤ s := hQ
  have hJpos : 0 < J := Nat.mul_pos hd (by omega : 0 < m)
  have hlo : 4*(d*J) ≤ s := by
    calc
      _ = m*(4*d^2) := by dsimp only [J]; ring
      _ ≤ s := Nat.div_mul_le_self _ _
  have hu : s < (m+1)*(4*d^2) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (show m < m+1 by omega)
  have hhi : s ≤ 8*(d*J) := by
    calc
      s ≤ (m+1)*(4*d^2) := hu.le
      _ ≤ (2*m)*(4*d^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp only [J]; ring
  have hQscale : Q ≤ 32*d*s*J := by
    calc
      Q ≤ s*s+s+s := Nat.sqrt_le_add Q
      _ ≤ 4*s*s := by nlinarith only [Nat.le_mul_self s]
      _ ≤ (4*(8*(d*J)))*s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 4 hhi)
      _ = _ := by ring
  have hdDJ : d ≤ d*J := by simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ J from hJpos)
  have hJDJ : J ≤ d*J := by simpa only [one_mul] using Nat.mul_le_mul_right J hd
  have hJs : J < s := by omega
  have hds : d ≤ s := by omega
  have hD : d*(J^2+d) < Q := by
    calc
      _ = d*J*J+d*d := by ring
      _ < d*J*s+d*s := by
        have hu := Nat.mul_lt_mul_of_pos_left hJs (Nat.mul_pos hd hJpos)
        have hv := Nat.mul_le_mul_left d hds
        omega
      _ = (d*J+d)*s := by ring
      _ ≤ s*s := Nat.mul_le_mul_right s (by omega)
      _ ≤ Q := Nat.sqrt_le Q
  exact ⟨J^2, m+8, J, hJpos, hJs.le.trans (Nat.sqrt_le_self Q), hD,
    stepanovRectangleDimension hd hm4 rfl,
    fun _ => stepanovRectangleNormalize rfl hJpos hJs.le hQscale⟩

/-- Below the rectangle threshold, the elementary d*Q count already suffices. -/
theorem stepanovSmallFieldBound {d Q N : ℕ} (hQ : Nat.sqrt Q < 16*d^2) (hN : N ≤ d*Q) :
    N ≤ Q+(d+d^2+d^3+32*d^2*(8+d))*Nat.sqrt Q := by
  let s := Nat.sqrt Q
  have hsq : Q ≤ (16*d^2+1)*s := by
    calc
      Q ≤ s*s+s+s := Nat.sqrt_le_add Q
      _ = (s+2)*s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by change Nat.sqrt Q+2 ≤ _; omega)
  have hc : d*(16*d^2+1) ≤ d+d^2+d^3+32*d^2*(8+d) := by
    nlinarith only [Nat.zero_le (d^2), Nat.zero_le (d^3)]
  calc
    N ≤ d*Q := hN
    _ ≤ d*((16*d^2+1)*s) := Nat.mul_le_mul_left _ hsq
    _ = (d*(16*d^2+1))*s := by ring
    _ ≤ (d+d^2+d^3+32*d^2*(8+d))*s := Nat.mul_le_mul_right s hc
    _ ≤ Q+(d+d^2+d^3+32*d^2*(8+d))*Nat.sqrt Q := Nat.le_add_left _ _


/-- A uniform square-root error follows by combining the elementary and rectangle counts. -/
theorem stepanovPointBoundFromRectangles {d Q N : ℕ} (hd : 1 ≤ d) (htriv : N ≤ d*Q)
    (hrect : ∀ A B J : ℕ, J ≤ Q → d*(A+d) < Q →
      (∑ r : Fin J, d*((A+d+2*d*r.val)+(B+d)+1)) < (d*A)*(d*B) →
      J*N ≤ d*((A+d)+Q*(B+d))+J*(d*(d-1)*d)) :
    N ≤ Q+(d+d^2+d^3+32*d^2*(8+d))*Nat.sqrt Q := by
  by_cases hbig : 16*d^2 ≤ Nat.sqrt Q
  · obtain ⟨A,B,J,_,hJ,hQ,hs,h⟩ := stepanovRectangleParameters d Q hd hbig
    exact h N (hrect A B J hJ hQ hs)
  · exact stepanovSmallFieldBound (Nat.lt_of_not_ge hbig) htriv

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

def planeErrorConstant (d : ℕ) : ℕ := d+d^2+d^3+32*d^2*(8+d)

theorem normalizedPlanePointCount {k : Type*} [Field k] [Fintype k]
    (F : Polynomial (Polynomial k)) (hm : F.Monic) (hi : Irreducible F)
    (hd : F.derivative ≠ 0) (hp : 0 < F.natDegree) (hF : planeBudget F F.natDegree) :
    (∑ x : k, (planeFibre F x).card) ≤
      Fintype.card k + planeErrorConstant F.natDegree * Nat.sqrt (Fintype.card k) := by
  have htriv : (∑ x : k, (planeFibre F x).card) ≤ F.natDegree * Fintype.card k := by
    calc
      _ ≤ ∑ _x : k, F.natDegree := Finset.sum_le_sum (fun x _ => fibreCardLe F hm x)
      _ = _ := by simp [mul_comm]
  exact stepanovPointBoundFromRectangles hp htriv (fun A B J hJ hQ hsize =>
    normalizedCurveFiniteBound F hm hi hd hp hF A B J hJ hQ hsize)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

noncomputable def curveShear (g : Polynomial k) :
    Polynomial (Polynomial k) ≃+* Polynomial (Polynomial k) :=
  (taylorEquiv g).toRingEquiv.trans Bivariate.swap.toRingEquiv

theorem curveShearC (g c : Polynomial k) : curveShear g (C c) = c.map C := by
  change Bivariate.swap (taylor g (C c)) = _
  rw [taylor_C,Bivariate.swap_C]

theorem curveShearX (g : Polynomial k) : curveShear g X = C X + g.map C := by
  change Bivariate.swap (taylor g X) = _
  rw [taylor_X,map_add,Bivariate.swap_Y,Bivariate.swap_C]

theorem curveShearMonomial (g c : Polynomial k) (n : ℕ) :
    curveShear g (monomial n c) = c.map C * (C X + g.map C)^n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, curveShearC, curveShearX]

theorem curveShearPoint (g : Polynomial k) (P : Polynomial (Polynomial k)) (x y : k) :
    planeEval (curveShear g P) x y = planeEval P y (x+g.eval y) := by
  have hmap (c : Polynomial k) : ((c.map C).map (evalRingHom x)).eval y = c.eval y := by
    have hh : (evalRingHom x).comp (C : k →+* Polynomial k) = RingHom.id k := by
      ext a; exact eval_C
    rw [map_map,hh,Polynomial.map_id]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    simp only [planeEval, Polynomial.map_add, eval_add] at hP hQ ⊢
    rw [hP,hQ]
  | monomial n c =>
    rw [curveShearMonomial]
    simp only [planeEval, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C,
      eval_mul, eval_pow, eval_add, eval_C, coe_evalRingHom, eval_X, hmap, map_monomial, eval_monomial]

theorem horizontalRow (P : Polynomial (Polynomial k)) (j : ℕ) :
    (mixedHasse P 1 0).coeff j = (P.coeff j).derivative := by
  rw [mixedHasseRow, hasseDeriv_zero, hasseDeriv_one,LinearMap.id_apply]

theorem horizontalAdd (P Q : Polynomial (Polynomial k)) :
    mixedHasse (P+Q) 1 0 = mixedHasse P 1 0 + mixedHasse Q 1 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [horizontalRow, coeff_add, coeff_add, horizontalRow, horizontalRow,derivative_add]

theorem horizontalMonomial (n : ℕ) (c : Polynomial k) :
    mixedHasse (monomial n c) 1 0 = monomial n c.derivative := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  simp only [horizontalRow, coeff_monomial_apply]
  split_ifs <;> simp

theorem curveShearDerivative (g : Polynomial k) (P : Polynomial (Polynomial k)) :
    (curveShear g P).derivative =
      curveShear g (mixedHasse P 1 0 + C g.derivative * P.derivative) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,derivative_add,hP,hQ,horizontalAdd,derivative_add,mul_add]
    simp only [map_add]
    ring
  | monomial n c =>
    rw [horizontalMonomial,derivative_monomial,map_add,map_mul,curveShearC,
      curveShearMonomial,curveShearMonomial,curveShearMonomial,derivative_mul,derivative_pow,derivative_add,
      derivative_C,zero_add,derivative_map,derivative_map]
    simp only [Polynomial.map_mul, Polynomial.map_natCast,C_eq_natCast]
    ring

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial

variable {k : Type*} [Field k]

theorem planeHorizontalDerivativeRow (F : Polynomial (Polynomial k)) (j : ℕ) :
    (mixedHasse F 1 0).coeff j = (F.coeff j).derivative := by
  rw [mixedHasseRow, hasseDeriv_zero', hasseDeriv_one']

/-- The simultaneous kernel of the two partials on a plane over a perfect
    field of positive characteristic consists of p-th powers. -/
theorem planePowOfZeroPartials (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (F : Polynomial (Polynomial k)) (hy : F.derivative = 0) (hx : mixedHasse F 1 0 = 0) :
    ∃ G : Polynomial (Polynomial k), G^p = F := by
  let φ := frobenius (Polynomial k) p
  let f := contract p F
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hrow (j : ℕ) : (F.coeff j).derivative = 0 := by
    rw [← planeHorizontalDerivativeRow, hx, coeff_zero]
  have hφ (j : ℕ) : f.coeff j ∈ φ.range := by
    dsimp only [f]
    rw [coeff_contract hp]
    refine ⟨(contract p (F.coeff (j*p))).map (frobeniusEquiv k p).symm, ?_⟩
    change ((contract p (F.coeff (j*p))).map (frobeniusEquiv k p).symm)^p = F.coeff (j*p)
    rw [← polynomial_expand_eq, expand_contract p (hrow (j*p)) hp]
  obtain ⟨G,hG⟩ := (mem_map_range φ).mpr hφ
  change G.map φ = f at hG
  refine ⟨G, ?_⟩
  calc
    G^p = (expand (Polynomial k) p G).map φ := (map_frobenius_expand p G).symm
    _ = expand (Polynomial k) p (G.map φ) := map_expand
    _ = expand (Polynomial k) p f := congrArg _ hG
    _ = F := expand_contract p hy hp

/-- In particular a finite field never has an irreducible plane polynomial
    with both coordinate derivatives zero, including a polynomial in only one coordinate. -/
theorem planeIrreduciblePartialNeZero [Finite k] {F : Polynomial (Polynomial k)} (hF : Irreducible F) :
    F.derivative ≠ 0 ∨ mixedHasse F 1 0 ≠ 0 := by
  by_cases hy : F.derivative = 0
  · right
    intro hx
    let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    obtain ⟨G,hG⟩ := planePowOfZeroPartials (ringChar k) F hy hx
    exact not_irreducible_pow (Fact.out : (ringChar k).Prime).ne_one (hG ▸ hF)
  · exact Or.inl hy

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial

variable {k : Type*} [Field k]

/-- Among two consecutive exponents, at least one survives in the ground field. -/
theorem planeShearChooseExponent (k : Type*) [Field k] (t : ℕ) :
    ∃ L : ℕ, t+1 < L ∧ L ≤ t+3 ∧ (L : k) ≠ 0 := by
  by_cases h : ((t+2 : ℕ) : k) = 0
  · refine ⟨t+3, by omega, by omega, ?_⟩
    change (((t+2).succ : ℕ) : k) ≠ 0
    rw [Nat.cast_succ, h, zero_add]
    exact one_ne_zero
  · exact ⟨t+2, by omega, by omega, h⟩

/-- A power shear with nonzero leading derivative cannot cancel the other derivative:
    in a row where the vertical derivative survives, its shifted degree is strictly larger. -/
theorem planeShearDerivativeOfSeparatedDegree {F : Polynomial (Polynomial k)} {t L : ℕ}
    (hF : planeBudget F t) (hL : t+1 < L) (hcast : (L : k) ≠ 0)
    (hn : F.derivative ≠ 0 ∨ mixedHasse F 1 0 ≠ 0) :
    (curveShear (X^L) F).derivative ≠ 0 := by
  intro hz
  rw [curveShearDerivative] at hz
  have he : mixedHasse F 1 0 + C (X^L : Polynomial k).derivative*F.derivative = 0 := by
    apply (curveShear (X^L : Polynomial k)).injective
    rwa [map_zero]
  by_cases hy : F.derivative = 0
  · exact (hn.resolve_left fun nh => nh hy) (by simpa only [hy, mul_zero, add_zero] using he)
  let j := F.derivative.natDegree
  have hj : F.derivative.coeff j ≠ 0 := by
    simpa only [j, coeff_natDegree] using leadingCoeff_ne_zero.mpr hy
  have hsmall : ((mixedHasse F 1 0).coeff j).natDegree ≤ t := by
    by_cases hx : (mixedHasse F 1 0).coeff j = 0
    · simp [hx]
    · have hb := mixedHasseBudget F t 1 0 hF j hx
      omega
  have hbig : ((X^L : Polynomial k).derivative * F.derivative.coeff j).natDegree =
      (F.derivative.coeff j).natDegree + (L-1) := by
    rw [derivative_X_pow, mul_assoc, natDegree_C_mul hcast, natDegree_X_pow_mul _ hj]
  have hrow : (mixedHasse F 1 0).coeff j +
      (X^L : Polynomial k).derivative * F.derivative.coeff j = 0 := by
    simpa only [coeff_add, coeff_C_mul, coeff_zero] using
      congrArg (fun P : Polynomial (Polynomial k) => P.coeff j) he
  rw [eq_neg_of_add_eq_zero_left hrow, natDegree_neg, hbig] at hsmall
  omega

theorem planeShearDerivativeNonzero [Fintype k] {F : Polynomial (Polynomial k)} {t : ℕ}
    (hI : Irreducible F) (hF : planeBudget F t) :
    ∃ L : ℕ, t+1 < L ∧ L ≤ t+3 ∧ (curveShear (X^L) F).derivative ≠ 0 := by
  obtain ⟨L,hL,hU,hcast⟩ := planeShearChooseExponent k t
  exact ⟨L,hL,hU,planeShearDerivativeOfSeparatedDegree hF hL hcast (planeIrreduciblePartialNeZero hI)⟩

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

noncomputable def shearHead (L : ℕ) : Polynomial (Polynomial k) := C X + X^L

theorem shearHeadProperties (L : ℕ) (hL : 0 < L) :
    (shearHead (k := k) L).Monic ∧ (shearHead (k := k) L).natDegree = L ∧
      planeBudget (shearHead (k := k) L) L := by
  have hC : planeBudget (C X : Polynomial (Polynomial k)) 1 := by
    simpa only [monomial_zero_left, natDegree_X, zero_add] using
      planeBudgetMonomial (X : Polynomial k) 0
  have hX : planeBudget ((X : Polynomial (Polynomial k))^L) L := by
    simpa only [natDegree_one, add_zero, X_pow_eq_monomial] using planeBudgetMonomial (1 : Polynomial k) L
  refine ⟨?_, ?_, planeBudgetAdd (planeBudgetMono hC hL) hX⟩
  · rw [shearHead,add_comm]
    exact monic_X_pow_add_C X hL.ne'
  · simp only [shearHead,natDegree_C_add,natDegree_X_pow]

theorem planeBudgetLift (c : Polynomial k) : planeBudget (c.map (C : k →+* Polynomial k)) c.natDegree := by
  intro j hn
  rw [coeff_map] at hn ⊢
  rw [natDegree_C, zero_add]
  exact le_natDegree_of_ne_zero (fun h => hn (by rw [h,map_zero]))

theorem curveShearDegree (P : Polynomial (Polynomial k)) (t L : ℕ) (hn : P ≠ 0)
    (hP : planeBudget P t) (hL : t < L) :
    let G := curveShear (X^L) P
    let T := P.natDegree*L+P.leadingCoeff.natDegree
    G.natDegree = T ∧ G.leadingCoeff = C P.leadingCoeff.leadingCoeff ∧ planeBudget G T := by
  classical
  let m := P.natDegree
  let T := m*L + P.leadingCoeff.natDegree
  let S (i : ℕ) := (P.coeff i).map C * (shearHead L)^i
  have ex : curveShear (X^L) P = ∑ i ∈ Finset.range (m+1), S i := by
    have h := congrArg (curveShear (X^L)) P.as_sum_range
    simpa only [m,S,shearHead,map_sum,curveShearMonomial,Polynomial.map_pow,map_X] using h
  obtain ⟨hm, hdg, hbudget⟩ := shearHeadProperties (k := k) L (by omega)
  have hrow (i : ℕ) : planeBudget (S i) ((P.coeff i).natDegree+i*L) :=
    planeBudgetMul (planeBudgetLift _) (planeBudgetPow hbudget i)
  have hcdeg (i : ℕ) : (P.coeff i).natDegree ≤ t := by
    by_cases hz : P.coeff i = 0
    · simp [hz]
    · have hh := hP i hz
      omega
  have hi (i : ℕ) (him : i < m) : (P.coeff i).natDegree + i*L < T := by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt him)
    rw [Nat.succ_mul] at h
    have hw := hcdeg i
    dsimp only [T]
    omega
  have htopG : planeBudget (curveShear (X^L) P) T := by
    rw [ex]
    apply planeBudgetSum
    intro i hx
    apply planeBudgetMono (hrow i)
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hx) with he|he
    · exact (hi i he).le
    · subst i
      simp [T,m,add_comm]
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hmap : P.leadingCoeff.map (C : k →+* Polynomial k) ≠ 0 :=
    (Polynomial.map_ne_zero_iff C_injective).mpr hlead
  have hdegS : (S m).natDegree = T := by
    change ((P.coeff P.natDegree).map C * (shearHead L)^m).natDegree = _
    rw [coeff_natDegree, natDegree_mul hmap (hm.pow m).ne_zero, natDegree_map_eq_of_injective C_injective,
      hm.natDegree_pow, hdg,add_comm]
  have hcoeff : (curveShear (X^L) P).coeff T = C P.leadingCoeff.leadingCoeff := by
    rw [ex,finsetSum_coeff,Finset.sum_range_succ]
    have hz : (∑ i ∈ Finset.range m, (S i).coeff T) = 0 := by
      apply Finset.sum_eq_zero
      intro i him
      exact coeff_eq_zero_of_natDegree_lt ((planeBudgetVertical _ (hrow i)).trans_lt (hi i (Finset.mem_range.mp him)))
    rw [hz,zero_add, ← hdegS,coeff_natDegree]
    change ((P.coeff P.natDegree).map C * (shearHead L)^m).leadingCoeff = _
    rw [coeff_natDegree, leadingCoeff_mul, (hm.pow m).leadingCoeff, mul_one, leadingCoeff_map_of_injective C_injective]
  have hn' : (curveShear (X^L) P).coeff T ≠ 0 := by
    rw [hcoeff]
    exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hlead)
  have hd : (curveShear (X^L) P).natDegree = T :=
    (planeBudgetVertical _ htopG).antisymm (le_natDegree_of_ne_zero hn')
  refine ⟨hd,?_,htopG⟩
  simpa only [← hd, coeff_natDegree] using hcoeff

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k]

noncomputable def fibrePairs (F : Polynomial (Polynomial k)) :
    (Σ x : k, ↥(planeFibre F x)) ≃ {z : k × k // planeEval F z.1 z.2 = 0} := by
  classical
  refine
    { toFun := fun v => ⟨(v.1,v.2.val),(Finset.mem_filter.mp v.2.property).2⟩
      invFun := fun z => ⟨z.val.1,⟨z.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨x,⟨y,hy⟩⟩
    rfl
  · rintro ⟨⟨x,y⟩,h⟩
    rfl

noncomputable def shearPairs (g : Polynomial k) (F : Polynomial (Polynomial k)) :
    {z : k × k // planeEval (curveShear g F) z.1 z.2 = 0} ≃
    {z : k × k // planeEval F z.1 z.2 = 0} where
  toFun v := ⟨(v.val.2,v.val.1 + g.eval v.val.2), (curveShearPoint g F _ _).symm.trans v.property⟩
  invFun v := ⟨(v.val.2 - g.eval v.val.1,v.val.1), by
    rw [curveShearPoint,sub_add_cancel]; exact v.property⟩
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl (sub_add_cancel _ _)

theorem shearPreservesPointCount (g : Polynomial k) (F : Polynomial (Polynomial k)) :
    (∑ x : k, (planeFibre (curveShear g F) x).card) = ∑ x : k, (planeFibre F x).card := by
  let e := ((fibrePairs (curveShear g F)).trans (shearPairs g F)).trans (fibrePairs F).symm
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr e

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k]

theorem scalarLeadingPlanePointCount (G : Polynomial (Polynomial k)) {c : k} (hc : c ≠ 0)
    (hl : G.leadingCoeff = C c) (hi : Irreducible G) (hd : G.derivative ≠ 0)
    (hG : planeBudget G G.natDegree) :
    (∑ x : k, (planeFibre G x).card) ≤ Fintype.card k +
      planeErrorConstant G.natDegree * Nat.sqrt (Fintype.card k) := by
  classical
  let v : k := c⁻¹
  let H : Polynomial (Polynomial k) := C (C v) * G
  have hv : v ≠ 0 := inv_ne_zero hc
  have huv : IsUnit (C (C v) : Polynomial (Polynomial k)) :=
    (((isUnit_iff_ne_zero.mpr hv).map (C : k →+* Polynomial k)).map (C : Polynomial k →+* Polynomial (Polynomial k)))
  have hm : H.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hl,←map_mul]
    simp [v,hc]
  have hirr : Irreducible H := (irreducible_isUnit_mul huv).mpr hi
  have hder : H.derivative ≠ 0 := by
    dsimp only [H]
    rw [derivative_C_mul]
    exact mul_ne_zero huv.ne_zero hd
  have hdeg : H.natDegree = G.natDegree := natDegree_C_mul (C_ne_zero.mpr hv)
  have hpos : 0 < H.natDegree := by
    by_contra! hz
    obtain ⟨u, hu⟩ := natDegree_eq_zero.mp (show H.natDegree = 0 by omega)
    rw [← hu, derivative_C] at hder
    exact hder rfl
  have hbC : planeBudget (C (C v) : Polynomial (Polynomial k)) 0 := by
    simpa only [monomial_zero_left, natDegree_C, zero_add] using planeBudgetMonomial (C v) 0
  have hH : planeBudget H H.natDegree := by
    rw [hdeg]
    simpa only [H,zero_add] using planeBudgetMul hbC hG
  have hxy (x y : k) : planeEval H x y = 0 ↔ planeEval G x y = 0 := by
    simp only [H,planeEval,Polynomial.map_mul,map_C,eval_C,coe_evalRingHom,eval_mul,mul_eq_zero,hv,false_or]
  have hpts (x : k) : planeFibre H x = planeFibre G x := by
    apply Finset.ext
    intro y
    exact ⟨fun hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hxy x y).1 (Finset.mem_filter.mp hy).2⟩,
      fun hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hxy x y).2 (Finset.mem_filter.mp hy).2⟩⟩
  simpa only [hpts,hdeg] using normalizedPlanePointCount H hm hirr hder hpos hH

theorem planeErrorMonotone : Monotone planeErrorConstant := by
  intro a b h
  unfold planeErrorConstant
  gcongr

theorem irreduciblePlanePointCount (F : Polynomial (Polynomial k)) (t : ℕ)
    (hi : Irreducible F) (hF : planeBudget F t) :
    (∑ x : k, (planeFibre F x).card) ≤
      Fintype.card k + planeErrorConstant (t*(t+4)) * Nat.sqrt (Fintype.card k) := by
  obtain ⟨L,hL,hL',hder⟩ := planeShearDerivativeNonzero hi hF
  let G := curveShear (X^L) F
  have hgi : Irreducible G := (MulEquiv.irreducible_iff (curveShear (X^L))).mpr hi
  have hn := hi.ne_zero
  obtain ⟨hdeg,hcoeff,hbudget⟩ := curveShearDegree F t L hn hF (by omega)
  have hG : planeBudget G G.natDegree := by simpa only [G,hdeg] using hbudget
  have hlead : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hc : F.leadingCoeff.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hlead
  have hrow := hF F.natDegree (show F.coeff F.natDegree ≠ 0 by rwa [coeff_natDegree])
  rw [coeff_natDegree] at hrow
  have hv := planeBudgetVertical F hF
  have hT : G.natDegree ≤ t*(t+4) := by
    rw [show G.natDegree = _ from hdeg]
    calc
      _ ≤ t*(t+3)+t := Nat.add_le_add (Nat.mul_le_mul hv hL') (by omega)
      _ = t*(t+4) := by ring
  calc
    _ = ∑ x : k, (planeFibre G x).card := (shearPreservesPointCount (X^L) F).symm
    _ ≤ _ := scalarLeadingPlanePointCount G hc hcoeff hgi hder hG
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (planeErrorMonotone hT)) _

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

noncomputable def projectCoefficients {A B : Type*} [Semiring A] [Semiring B] (f : A →+ B) :
    Polynomial A →+ Polynomial B where
  toFun P := ⟨P.coeff.mapRange f (map_zero f)⟩
  map_zero' := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact map_zero f
  map_add' P Q := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact map_add f _ _

theorem projectCoefficient {A B : Type*} [Semiring A] [Semiring B] (f : A →+ B)
    (P : Polynomial A) (i : ℕ) : (projectCoefficients f P).coeff i = f (P.coeff i) := rfl

theorem projectMonomial {A B : Type*} [Semiring A] [Semiring B] (f : A →+ B)
    (i : ℕ) (c : A) : projectCoefficients f (monomial i c) = monomial i (f c) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [projectCoefficient, coeff_monomial_apply,coeff_monomial_apply]
  split_ifs <;> simp

theorem projectDegree {A B : Type*} [Semiring A] [Semiring B] (f : A →+ B)
    (P : Polynomial A) : (projectCoefficients f P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [projectCoefficient,coeff_eq_zero_of_natDegree_lt hi,map_zero]

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def projectPlane (φ : Ω →ₗ[k] k) :
    Polynomial (Polynomial Ω) →+ Polynomial (Polynomial k) :=
  projectCoefficients (projectCoefficients φ.toAddMonoidHom)

theorem projectedPlaneBudget (φ : Ω →ₗ[k] k) {F : Polynomial (Polynomial Ω)} {t : ℕ}
    (h : planeBudget F t) : planeBudget (projectPlane φ F) t := by
  intro j hn
  change projectCoefficients φ.toAddMonoidHom (F.coeff j) ≠ 0 at hn
  have hF : F.coeff j ≠ 0 := fun hz => hn (by rw [hz,map_zero])
  exact (Nat.add_le_add_right (projectDegree _ _) _).trans (h j hF)

theorem projectedPlaneMonic (φ : Ω →ₗ[k] k) (hφ : φ 1 = 1)
    (F : Polynomial (Polynomial Ω)) (hm : F.Monic) :
    (projectPlane φ F).Monic ∧ (projectPlane φ F).natDegree = F.natDegree := by
  have hi := projectDegree (projectCoefficients φ.toAddMonoidHom) F
  have h : (projectPlane φ F).coeff F.natDegree = 1 := by
    change projectCoefficients φ.toAddMonoidHom (F.coeff F.natDegree) = 1
    rw [coeff_natDegree,hm.leadingCoeff]
    simpa only [monomial_zero_left,C_1,LinearMap.toAddMonoidHom_coe,hφ] using
      projectMonomial φ.toAddMonoidHom 0 1
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hi h,
    hi.antisymm (le_natDegree_of_ne_zero (h ▸ one_ne_zero))⟩

theorem projectionEvalAt (φ : Ω →ₗ[k] k) (P : Polynomial Ω) (x : k) :
    (projectCoefficients φ.toAddMonoidHom P).eval x = φ (P.eval (algebraMap k Ω x)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,eval_add,eval_add,φ.map_add,hP,hQ]
  | monomial n a =>
    rw [projectMonomial,eval_monomial,eval_monomial]
    simpa only [LinearMap.toAddMonoidHom_coe,Algebra.smul_def,Algebra.algebraMap_self_apply,map_pow,mul_comm] using
      (φ.map_smul (x^n) a).symm

theorem projectionPlaneEvalAt (φ : Ω →ₗ[k] k) (F : Polynomial (Polynomial Ω)) (x y : k) :
    planeEval (projectPlane φ F) x y = φ (planeEval F (algebraMap k Ω x) (algebraMap k Ω y)) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    rw [map_add]
    simp only [planeEval,Polynomial.map_add,eval_add,φ.map_add] at hF hG ⊢
    rw [hF,hG]
  | monomial n a =>
    change planeEval (projectCoefficients _ (monomial n a)) x y = _
    rw [projectMonomial]
    simp only [planeEval,map_monomial,eval_monomial,coe_evalRingHom,projectionEvalAt]
    simpa only [LinearMap.toAddMonoidHom_coe,Algebra.smul_def,Algebra.algebraMap_self_apply,map_pow,mul_comm] using
      (φ.map_smul (y^n) (a.eval (algebraMap k Ω x))).symm

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def liftedPlane (Ω : Type*) [Field Ω] [Algebra k Ω] (G : Polynomial (Polynomial k)) :
    Polynomial (Polynomial Ω) := G.map (mapRingHom (algebraMap k Ω))

theorem liftedPlaneBudget (Ω : Type*) [Field Ω] [Algebra k Ω] {G : Polynomial (Polynomial k)} {t : ℕ}
    (hG : planeBudget G t) : planeBudget (liftedPlane Ω G) t := by
  intro j hj
  change (G.map (mapRingHom (algebraMap k Ω))).coeff j ≠ 0 at hj
  rw [coeff_map,coe_mapRingHom] at hj
  have h := hG j (fun hz => hj (by rw [hz,Polynomial.map_zero]))
  change ((G.map (mapRingHom (algebraMap k Ω))).coeff j).natDegree + j ≤ t
  rw [coeff_map,coe_mapRingHom]
  exact (Nat.add_le_add_right natDegree_map_le _).trans h

theorem liftedPlaneEval (Ω : Type*) [Field Ω] [Algebra k Ω] (G : Polynomial (Polynomial k)) (x y : k) :
    planeEval (liftedPlane Ω G) (algebraMap k Ω x) (algebraMap k Ω y) = algebraMap k Ω (planeEval G x y) := by
  induction G using Polynomial.induction_on' with
  | add A B hA hB =>
    simp only [liftedPlane,planeEval,Polynomial.map_add,eval_add,map_add] at hA hB ⊢
    rw [hA,hB]
  | monomial n c =>
    simp only [liftedPlane,planeEval,map_monomial,eval_monomial,coe_mapRingHom,coe_evalRingHom,
      eval_map_apply,map_mul,map_pow]

noncomputable def subfieldFibre [Fintype k] (F : Polynomial (Polynomial Ω)) (x : k) : Finset k := by
  classical
  exact Finset.univ.filter (fun y => planeEval F (algebraMap k Ω x) (algebraMap k Ω y) = 0)

theorem subfieldPolynomialZeros (P : Polynomial Ω) (hn : P ≠ 0) (S : Finset k)
    (hS : ∀ x ∈ S, P.eval (algebraMap k Ω x) = 0) : S.card ≤ P.natDegree := by
  classical
  rw [← Finset.card_image_of_injective S (algebraMap k Ω).injective]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_roots hn).mpr (hS s hs)

theorem subfieldIntersection [Fintype k] (F H : Polynomial (Polynomial Ω))
    (hm : F.Monic) (hi : Irreducible F) (hd : F.natDegree ≠ 0) (hn : ¬ F ∣ H)
    (t : ℕ) (hF : planeBudget F F.natDegree) (hH : planeBudget H t)
    (hh : ∀ x : k, ∀ y ∈ subfieldFibre F x, planeEval H (algebraMap k Ω x) (algebraMap k Ω y) = 0) :
    (∑ x : k, (subfieldFibre F x).card) ≤ (F.natDegree*t)*F.natDegree := by
  classical
  let R := F.resultant H
  have hR : R ≠ 0 := resultantNonzeroOfMonicIrreducible F H hm hi hn
  let S := Finset.univ.filter (fun x : k => R.eval (algebraMap k Ω x) = 0)
  have hS : S.card ≤ F.natDegree*t :=
    (subfieldPolynomialZeros R hR S (fun x hx => (Finset.mem_filter.mp hx).2)).trans (planeResultantDegree F H t hF hH)
  have hf (x : k) : (subfieldFibre F x).card ≤ F.natDegree := by
    apply le_trans (b := (F.map (evalRingHom (algebraMap k Ω x))).natDegree)
    · apply subfieldPolynomialZeros _ (hm.map _).ne_zero
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    · exact natDegree_map_le
  have he (x : k) (hx : x ∉ S) : (subfieldFibre F x).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      commonRootResultantEval F H hd _ _ (Finset.mem_filter.mp hy).2 (hh x y hy)⟩)
  calc
    _ = ∑ x ∈ S, (subfieldFibre F x).card :=
      (Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => he x hx)).symm
    _ ≤ ∑ _x ∈ S, F.natDegree := Finset.sum_le_sum (fun x _ => hf x)
    _ = S.card * F.natDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hS

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Fintype k]

theorem subfieldMonicPointCount (F : Polynomial (Polynomial Ω)) (hm : F.Monic)
    (hi : Irreducible F) (hF : planeBudget F F.natDegree) :
    (∑ x : k, (subfieldFibre F x).card) ≤ Fintype.card k +
      planeErrorConstant (F.natDegree*(F.natDegree+4)) * Nat.sqrt (Fintype.card k) := by
  classical
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:Ω) ≠ 0)
  let G := projectPlane φ F
  let E := liftedPlane Ω G
  obtain ⟨hgm,hgdeg⟩ := projectedPlaneMonic φ hφ F hm
  have hG : planeBudget G F.natDegree := projectedPlaneBudget φ hF
  have hE : planeBudget E F.natDegree := liftedPlaneBudget Ω hG
  have hf (x y : k) (hy : y ∈ subfieldFibre F x) : planeEval G x y = 0 := by
    dsimp only [G]
    rw [projectionPlaneEvalAt,(Finset.mem_filter.mp hy).2,map_zero]
  by_cases hdiv : F ∣ E
  · have heq : E = F := eq_of_monic_of_dvd_of_natDegree_le hm (hgm.map _) hdiv (planeBudgetVertical E hE)
    have hgi : Irreducible G := Polynomial.Monic.irreducible_of_irreducible_map _ G hgm (show Irreducible E by rwa [heq])
    calc
      _ ≤ ∑ x : k, (planeFibre G x).card := Finset.sum_le_sum (fun x _ => Finset.card_le_card
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf x y hy⟩))
      _ ≤ _ := irreduciblePlanePointCount G F.natDegree hgi hG
  · have hd : F.natDegree ≠ 0 := by
      intro e
      obtain ⟨v,hv⟩ := natDegree_eq_zero.mp e
      have hc := hm.leadingCoeff
      rw [← hv,leadingCoeff_C] at hc
      exact hi.not_isUnit (by rw [← hv,hc,C_1]; exact isUnit_one)
    have he := subfieldIntersection F E hm hi hd hdiv F.natDegree hF hE (fun x y hy => by
      dsimp only [E]
      rw [liftedPlaneEval, hf x y hy,map_zero])
    let d := F.natDegree
    have hD : d ≤ d*(d+4) := by
      simpa only [mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d+4 by omega)
    have hsmall : d*d*d ≤ planeErrorConstant d := by
      unfold planeErrorConstant
      rw [mul_assoc,← pow_three]
      omega
    have hC := hsmall.trans (planeErrorMonotone hD)
    have hs : 1 ≤ Nat.sqrt (Fintype.card k) := Nat.sqrt_pos.mpr Fintype.card_pos
    exact he.trans ((hC.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (planeErrorConstant (d*(d+4))) hs)).trans
      (Nat.le_add_left _ _))

noncomputable def subfieldPairs (F : Polynomial (Polynomial Ω)) :
    (Σ x : k, ↥(subfieldFibre F x)) ≃
      {z : k × k // planeEval F (algebraMap k Ω z.1) (algebraMap k Ω z.2) = 0} := by
  classical
  refine
    { toFun := fun v => ⟨(v.1,v.2.val),(Finset.mem_filter.mp v.2.property).2⟩
      invFun := fun z => ⟨z.val.1,⟨z.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨x,⟨y,hy⟩⟩; rfl
  · rintro ⟨⟨x,y⟩,h⟩; rfl

omit [Fintype k] in
theorem subfieldShearEval (L : ℕ) (F : Polynomial (Polynomial Ω)) (x y : k) :
    planeEval (curveShear (X^L) F) (algebraMap k Ω x) (algebraMap k Ω y) =
    planeEval F (algebraMap k Ω y) (algebraMap k Ω (x+y^L)) := by
  rw [curveShearPoint,eval_pow,eval_X,map_add,map_pow]

theorem subfieldShearPointCount (L : ℕ) (F : Polynomial (Polynomial Ω)) :
    (∑ x : k, (subfieldFibre (curveShear (X^L) F) x).card) = ∑ x : k, (subfieldFibre F x).card := by
  let e : {z : k × k // planeEval (curveShear (X^L) F) (algebraMap k Ω z.1) (algebraMap k Ω z.2) = 0} ≃
      {z : k × k // planeEval F (algebraMap k Ω z.1) (algebraMap k Ω z.2) = 0} :=
    { toFun := fun v => ⟨(v.val.2,v.val.1+v.val.2^L),(subfieldShearEval L F _ _).symm.trans v.property⟩
      invFun := fun v => ⟨(v.val.2-v.val.1^L,v.val.1),by rw [subfieldShearEval,sub_add_cancel]; exact v.property⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (sub_add_cancel _ _)) }
  let E := ((subfieldPairs (k := k) (curveShear (X^L) F)).trans e).trans (subfieldPairs F).symm
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr E

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Fintype k]

def subfieldPlaneError (t : ℕ) : ℕ :=
  let D := t*(t+2)
  planeErrorConstant (D*(D+4))

theorem subfieldScalarPointCount (G : Polynomial (Polynomial Ω)) {c : Ω} (hc : c ≠ 0)
    (hl : G.leadingCoeff = C c) (hi : Irreducible G) (hG : planeBudget G G.natDegree) :
    (∑ x : k, (subfieldFibre G x).card) ≤ Fintype.card k +
      planeErrorConstant (G.natDegree*(G.natDegree+4)) * Nat.sqrt (Fintype.card k) := by
  classical
  let v : Ω := c⁻¹
  let H : Polynomial (Polynomial Ω) := C (C v)*G
  have hv : v ≠ 0 := inv_ne_zero hc
  have hu : IsUnit (C (C v) : Polynomial (Polynomial Ω)) :=
    (((isUnit_iff_ne_zero.mpr hv).map (C : Ω →+* Polynomial Ω)).map (C : Polynomial Ω →+* Polynomial (Polynomial Ω)))
  have hm : H.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hl,←map_mul]
    simp [v,hc]
  have hg : H.natDegree = G.natDegree := natDegree_C_mul (C_ne_zero.mpr hv)
  have hb : planeBudget (C (C v) : Polynomial (Polynomial Ω)) 0 := by
    simpa only [monomial_zero_left,natDegree_C,zero_add] using planeBudgetMonomial (C v) 0
  have hh : planeBudget H H.natDegree := by
    rw [hg]
    simpa only [H,zero_add] using planeBudgetMul hb hG
  have he (x y : k) : planeEval H (algebraMap k Ω x) (algebraMap k Ω y) = 0 ↔
      planeEval G (algebraMap k Ω x) (algebraMap k Ω y) = 0 := by
    simp only [H,planeEval,Polynomial.map_mul,map_C,eval_C,coe_evalRingHom,eval_mul,mul_eq_zero,hv,false_or]
  have hf (x : k) : subfieldFibre H x = subfieldFibre G x := by
    apply Finset.ext
    intro y
    exact ⟨fun hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he x y).1 (Finset.mem_filter.mp hy).2⟩,
      fun hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he x y).2 (Finset.mem_filter.mp hy).2⟩⟩
  simpa only [hf,hg] using subfieldMonicPointCount (k := k) H hm ((irreducible_isUnit_mul hu).mpr hi) hh

theorem subfieldIrreduciblePlanePointCount (F : Polynomial (Polynomial Ω)) (t : ℕ)
    (hi : Irreducible F) (hF : planeBudget F t) :
    (∑ x : k, (subfieldFibre F x).card) ≤
      Fintype.card k + subfieldPlaneError t * Nat.sqrt (Fintype.card k) := by
  let L := t+1
  let G := curveShear (X^L) F
  have hgi : Irreducible G := (MulEquiv.irreducible_iff (curveShear (X^L))).mpr hi
  have hn := hi.ne_zero
  obtain ⟨hdeg,hl,hbudget⟩ := curveShearDegree F t L hn hF (by dsimp [L]; omega)
  have hb : planeBudget G G.natDegree := by simpa only [G,hdeg] using hbudget
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hc : F.leadingCoeff.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hlc
  have hrow := hF F.natDegree (show F.coeff F.natDegree ≠ 0 by rwa [coeff_natDegree])
  rw [coeff_natDegree] at hrow
  have hbound : G.natDegree ≤ t*(t+2) := by
    rw [show G.natDegree = _ from hdeg]
    calc
      _ ≤ t*(t+1)+t := Nat.add_le_add (Nat.mul_le_mul_right (t+1) (planeBudgetVertical F hF)) (by omega)
      _ = t*(t+2) := by ring
  have hC : planeErrorConstant (G.natDegree*(G.natDegree+4)) ≤ subfieldPlaneError t :=
    planeErrorMonotone (Nat.mul_le_mul hbound (Nat.add_le_add_right hbound 4))
  calc
    _ = ∑ x : k, (subfieldFibre G x).card := (subfieldShearPointCount L F).symm
    _ ≤ _ := subfieldScalarPointCount G hc hl hgi hb
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _

end GoldbachDesk.Hayes
