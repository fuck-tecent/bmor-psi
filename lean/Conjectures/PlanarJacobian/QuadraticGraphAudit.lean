import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination


namespace QuadraticGraphAudit

variable {R : Type*} [CommRing R]

def shape (a b c d e f x y : R) := a + b*x + c*y + d*x^2 + e*x*y + f*y^2
def slopeX (b d e x y : R) := b + 2*d*x + e*y
def slopeY (c e f x y : R) := c + e*x + 2*f*y

def g1x (a b c d e f x y : R) :=
  let h := 1+2*x*y
  let l := 2+3*x*y
  3*h^2*(2*y)*shape a b c d e f x y+h^3*slopeX b d e x y+
    4*y^2*((2*y)*l+h*(3*y))

def g1y (a b c d e f x y : R) :=
  let h := 1+2*x*y
  let l := 2+3*x*y
  3*h^2*(2*x)*shape a b c d e f x y+h^3*slopeY c e f x y+
    8*y*h*l+4*y^2*((2*x)*l+h*(3*x))

def g2x (a b c d e f x y : R) :=
  let h := 1+2*x*y
  let l := 2+3*x*y
  3*h^2*shape a b c d e f x y+
    3*x*(2*h*(2*y)*shape a b c d e f x y+h^2*slopeX b d e x y)+
    12*y^2*l+12*x*y^2*(3*y)

def g2y (a b c d e f x y : R) :=
  let h := 1+2*x*y
  let l := 2+3*x*y
  1+3*x*(2*h*(2*x)*shape a b c d e f x y+h^2*slopeY c e f x y)+
    24*x*y*l+12*x*y^2*(3*x)

def g3x (a b c d e f x y : R) :=
  -1+6*x*y+3*x^2*shape a b c d e f x y+x^3*slopeX b d e x y

def g3y (_a _b c _d e f x y : R) := 3*x^2+x^3*slopeY c e f x y

end QuadraticGraphAudit

namespace QuadraticGraphAudit

open MvPolynomial

private def QRep {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b c d e f : k, F = C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2

private def ARep {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  ∃ a b c d : k, F = C a + C b * X 0 + C c * X 1 + C d * X 2

theorem quad_repr {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k) (hd : F.totalDegree ≤ 2) :
    ∃ a b c d e f : k, F = C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2 := by
  classical
  change QRep F
  suffices h : QRep (∑ v ∈ F.support, monomial v (F.coeff v)) by rwa [← F.as_sum] at h
  apply Finset.sum_induction _ QRep
  · rintro _ _ ⟨a,b,c,d,e,f,rfl⟩ ⟨A,B,C',D,E,G,rfl⟩
    exact ⟨a+A,b+B,c+C',d+D,e+E,f+G,by simp only [map_add]; ring⟩
  · exact ⟨0,0,0,0,0,0,by simp⟩
  · intro v hv
    have deg := (le_totalDegree hv).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at deg
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have cases : (v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 0) ∨
        (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 2 ∧ v 1 = 0) ∨
        (v 0 = 1 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 2) := by omega
    rcases cases with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
    · exact ⟨F.coeff v,0,0,0,0,0,by simp [h,j]⟩
    · exact ⟨0,F.coeff v,0,0,0,0,by simp [h,j]⟩
    · exact ⟨0,0,F.coeff v,0,0,0,by simp [h,j]⟩
    · exact ⟨0,0,0,F.coeff v,0,0,by simp [h,j]⟩
    · exact ⟨0,0,0,0,F.coeff v,0,by simp [h,j,mul_assoc]⟩
    · exact ⟨0,0,0,0,0,F.coeff v,by simp [h,j]⟩

theorem aff_repr {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) (hd : F.totalDegree ≤ 1) :
    ∃ a b c d : k, F = C a + C b * X 0 + C c * X 1 + C d * X 2 := by
  classical
  change ARep F
  suffices h : ARep (∑ v ∈ F.support, monomial v (F.coeff v)) by rwa [← F.as_sum] at h
  apply Finset.sum_induction _ ARep
  · rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨A,B,C',D,rfl⟩
    exact ⟨a+A,b+B,c+C',d+D,by simp only [map_add]; ring⟩
  · exact ⟨0,0,0,0,by simp⟩
  · intro v hv
    have deg := (le_totalDegree hv).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at deg
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    have cases : (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0) ∨
        (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) := by omega
    rcases cases with ⟨h,j,l⟩|⟨h,j,l⟩|⟨h,j,l⟩|⟨h,j,l⟩
    · exact ⟨F.coeff v,0,0,0,by simp [h,j,l]⟩
    · exact ⟨0,F.coeff v,0,0,by simp [h,j,l]⟩
    · exact ⟨0,0,F.coeff v,0,by simp [h,j,l]⟩
    · exact ⟨0,0,0,F.coeff v,by simp [h,j,l]⟩

end QuadraticGraphAudit

namespace QuadraticGraphAudit

-- Finite evaluation certificate for the incompatible three Jacobian minors.
set_option maxHeartbeats 4000000 in
theorem field_zero {k : Type*} [Field k] [CharZero k] (a b c d e f r s t w : k)
    (H : ∀ x y : k,
      r * (g1x a b c d e f x y * g2y a b c d e f x y - g1y a b c d e f x y * g2x a b c d e f x y) +
      s * (g1x a b c d e f x y * g3y a b c d e f x y - g1y a b c d e f x y * g3x a b c d e f x y) +
      t * (g2x a b c d e f x y * g3y a b c d e f x y - g2y a b c d e f x y * g3x a b c d e f x y) = w) : w = 0 := by
  have h0 := H 1 (-1 / 2)
  have h1 := H (-1) (1 / 2)
  have h2 := H 2 (-1 / 4)
  have h3 := H (-2) (1 / 4)
  have h4 := H (1 / 2) (-1)
  have h5 := H (-1 / 2) 1
  have h6 := H 3 (-1 / 6)
  have h7 := H 0 0
  have h8 := H 0 1
  norm_num [g1x, g1y, g2x, g2y, g3x, g3y, shape, slopeX, slopeY] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hr : r = 0 := by
    linear_combination (-1) * h0 + (-1 / 2) * h1 + (2 / 5) * h2 + (2 / 25) * h3 + (16 / 25) * h4 + (16 / 35) * h5 + (-27 / 350) * h6
  subst r
  have hs : s = 0 := by
    linear_combination (-1 / 36) * h7 + (1 / 36) * h8 + (-4 / 81) * h0 + (4 / 81) * h1 + (2 / 405) * h2 + (-2 / 405) * h3 + (32 / 405) * h4 + (-32 / 405) * h5
  subst s
  have ht : t = 0 := by
    linear_combination (-1 / 6) * h7 + (-1 / 9) * h0 + (1 / 27) * h1 + (1 / 108) * h2 + (-1 / 180) * h3 + (32 / 135) * h4
  subst t
  linear_combination (-1) * h7

end QuadraticGraphAudit
namespace QuadraticGraphAudit

open MvPolynomial

variable {k : Type*} [Field k] [CharZero k]

private def curve1 {R : Type*} [CommRing R] (x y z : R) :=
  let h := 1+2*x*y
  h^3*z + 4*y^2*h*(2+3*x*y)

private def curve2 {R : Type*} [CommRing R] (x y z : R) :=
  let h := 1+2*x*y
  y + 3*x*h^2*z + 12*x*y^2*(2+3*x*y)

private def curve3 {R : Type*} [CommRing R] (x y z : R) :=
  -x+3*x^2*y+x^3*z

set_option maxHeartbeats 1000000 in
private theorem eval_slopes (a b c d e f s t : k) :
    let x := (X 0 : MvPolynomial (Fin 2) k)
    let y := (X 1 : MvPolynomial (Fin 2) k)
    let z := shape (C a) (C b) (C c) (C d) (C e) (C f) x y
    let E := eval (![s,t] : Fin 2 → k)
    E (pderiv 0 (curve1 x y z)) = g1x a b c d e f s t ∧
    E (pderiv 1 (curve1 x y z)) = g1y a b c d e f s t ∧
    E (pderiv 0 (curve2 x y z)) = g2x a b c d e f s t ∧
    E (pderiv 1 (curve2 x y z)) = g2y a b c d e f s t ∧
    E (pderiv 0 (curve3 x y z)) = g3x a b c d e f s t ∧
    E (pderiv 1 (curve3 x y z)) = g3y a b c d e f s t := by
  classical
  have pnum (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
      pderiv i (ofNat(n) : MvPolynomial (Fin 2) k) = 0 := (pderiv i).map_natCast n
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [curve1, curve2, curve3, shape, g1x, g1y, g2x, g2y, g3x, g3y, slopeX, slopeY,
      pderiv_X, pnum] <;> ring <;> simp

omit [CharZero k] in
private theorem proj_det (u0 u1 u2 u3 v0 v1 v2 v3 : k) (f g h : MvPolynomial (Fin 2) k) :
    let J (P Q : MvPolynomial (Fin 2) k) :=
      pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
    J (C u0+C u1*f+C u2*g+C u3*h) (C v0+C v1*f+C v2*g+C v3*h) =
      C (u1*v2-u2*v1)*J f g + C (u1*v3-u3*v1)*J f h + C (u2*v3-u3*v2)*J g h := by
  simp only [map_add, map_sub, map_mul, pderiv_C_mul, pderiv_C, zero_add]
  ring

end QuadraticGraphAudit

open MvPolynomial QuadraticGraphAudit

theorem Conjectures.PlanarJacobian.QuadraticGraphAudit : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let A3 := MvPolynomial (Fin 3) k
    let X3 : Fin 3 → A3 := MvPolynomial.X
    let x := X3 0
    let y := X3 1
    let z := X3 2
    let h := 1 + 2 * x * y
    let G : Fin 3 → A3 := ![
      h ^ 3 * z + 4 * y ^ 2 * h * (2 + 3 * x * y),
      y + 3 * x * h ^ 2 * z + 12 * x * y ^ 2 * (2 + 3 * x * y),
      -x + 3 * x ^ 2 * y + x ^ 3 * z]
    let pull : (Fin 3 → A) → A3 → A := fun S P =>
      MvPolynomial.bind₁ (fun i => MvPolynomial.bind₁ S (G i)) P
    ∀ (φ : A) (U V : A3), φ.totalDegree ≤ 2 →
      MvPolynomial.eval (![1, 0] : Fin 2 → k) φ = 1 →
      MvPolynomial.eval (![0, 3] : Fin 2 → k) φ = -71 →
      U.totalDegree ≤ 1 → V.totalDegree ≤ 1 →
      ∀ c : k, c ≠ 0 → J (pull ![X 0, X 1, φ] U) (pull ![X 0, X 1, φ] V) ≠
        MvPolynomial.C c) := by
  classical
  intro k _ _
  intro A vars J A3 vars3 x3 y3 z3 h3 G pull φ U V hφ _ _ hU hV w hw hj
  obtain ⟨a,b,c,d,e,f,hφeq⟩ := quad_repr φ hφ
  obtain ⟨u0,u1,u2,u3,hUeq⟩ := aff_repr U hU
  obtain ⟨v0,v1,v2,v3,hVeq⟩ := aff_repr V hV
  let x := (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
  let y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
  let z := shape (C a) (C b) (C c) (C d) (C e) (C f) x y
  let P := QuadraticGraphAudit.curve1 x y z
  let Q := QuadraticGraphAudit.curve2 x y z
  let R := QuadraticGraphAudit.curve3 x y z
  let S : Fin 3 → A := ![x,y,φ]
  have bindnum (T : Fin 3 → A) (n : ℕ) [n.AtLeastTwo] :
      bind₁ T (ofNat(n) : A3) = ofNat(n) := map_natCast _ n
  have lift_aff (v : A3) (a0 a1 a2 a3 : k)
      (hv : v = C a0+C a1*MvPolynomial.X 0+C a2*MvPolynomial.X 1+C a3*MvPolynomial.X 2) :
      pull S v = C a0+C a1*P+C a2*Q+C a3*R := by
    rw [hv]
    dsimp only [pull]
    simp [map_add, map_mul, bind₁_X_right, bind₁_C_right, G, h3, x3, y3, z3, vars3,
      bindnum, P, Q, R, S, x, y, QuadraticGraphAudit.curve1, QuadraticGraphAudit.curve2,
      QuadraticGraphAudit.curve3, hφeq, z, shape]
  change J (pull S U) (pull S V) = C w at hj
  rw [lift_aff U u0 u1 u2 u3 hUeq, lift_aff V v0 v1 v2 v3 hVeq] at hj
  have hdet := (QuadraticGraphAudit.proj_det u0 u1 u2 u3 v0 v1 v2 v3 P Q R).symm.trans hj
  apply hw
  apply field_zero a b c d e f (u1*v2-u2*v1) (u1*v3-u3*v1) (u2*v3-u3*v2) w
  intro s t
  obtain ⟨h1x,h1y,h2x,h2y,h3x,h3y⟩ := QuadraticGraphAudit.eval_slopes a b c d e f s t
  let E := MvPolynomial.eval (![s,t] : Fin 2 → k)
  have hh := congrArg E hdet
  change E (pderiv 0 P) = _ at h1x
  change E (pderiv 1 P) = _ at h1y
  change E (pderiv 0 Q) = _ at h2x
  change E (pderiv 1 Q) = _ at h2y
  change E (pderiv 0 R) = _ at h3x
  change E (pderiv 1 R) = _ at h3y
  simpa only [map_add, map_sub, map_mul, E, eval_C, h1x,h1y,h2x,h2y,h3x,h3y] using hh
