import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases


namespace AffineSectionAudit

open MvPolynomial

private def ARep {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  ∃ a b c d : k, F = C a + C b * X 0 + C c * X 1 + C d * X 2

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


private def A2Rep {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b c : k, F = C a + C b * X 0 + C c * X 1

private theorem aff2_repr {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k) (hd : F.totalDegree ≤ 1) :
    ∃ a b c : k, F = C a + C b * X 0 + C c * X 1 := by
  classical
  change A2Rep F
  suffices h : A2Rep (∑ v ∈ F.support, monomial v (F.coeff v)) by rwa [← F.as_sum] at h
  apply Finset.sum_induction _ A2Rep
  · rintro _ _ ⟨a,b,c,rfl⟩ ⟨A,B,C',rfl⟩
    exact ⟨a+A,b+B,c+C',by simp only [map_add]; ring⟩
  · exact ⟨0,0,0,by simp⟩
  · intro v hv
    have deg := (le_totalDegree hv).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at deg
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have cases : (v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 0) ∨
        (v 0 = 0 ∧ v 1 = 1) := by omega
    rcases cases with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
    · exact ⟨F.coeff v,0,0,by simp [h,j]⟩
    · exact ⟨0,F.coeff v,0,by simp [h,j]⟩
    · exact ⟨0,0,F.coeff v,by simp [h,j]⟩

end AffineSectionAudit

namespace AffineSectionAudit

variable {R : Type*} [CommRing R]

def dir1 (x y z dx dy dz : R) : R :=
  let h := 1 + 2*x*y
  let l := 2 + 3*x*y
  let dj := dx*y + x*dy
  3*h^2*(2*dj)*z + h^3*dz + 8*y*dy*h*l +
    4*y^2*((2*dj)*l + h*(3*dj))

def dir2 (x y z dx dy dz : R) : R :=
  let h := 1 + 2*x*y
  let l := 2 + 3*x*y
  let dj := dx*y + x*dy
  dy + 3*dx*h^2*z + 3*x*(2*h*(2*dj)*z+h^2*dz) +
    12*dx*y^2*l + 24*x*y*dy*l + 12*x*y^2*(3*dj)

def dir3 (x y z dx dy dz : R) : R :=
  -dx + 6*x*dx*y + 3*x^2*dy + 3*x^2*dx*z + x^3*dz

def detDir (x y z dx dy dz ex ey ez r s t : R) : R :=
  r*(dir1 x y z dx dy dz * dir2 x y z ex ey ez -
     dir1 x y z ex ey ez * dir2 x y z dx dy dz) +
  s*(dir1 x y z dx dy dz * dir3 x y z ex ey ez -
     dir1 x y z ex ey ez * dir3 x y z dx dy dz) +
  t*(dir2 x y z dx dy dz * dir3 x y z ex ey ez -
     dir2 x y z ex ey ez * dir3 x y z dx dy dz)

end AffineSectionAudit

namespace AffineSectionAudit

-- The seven specializations give a nonsingular rational linear system.
set_option maxHeartbeats 6000000 in
theorem line_cert {k : Type*} [Field k] [CharZero k] (S T r s t c : k)
    (H : ∀ u : k, detDir (1-u) (3*u) (1-72*u) (-1) 3 (-72) 0 S T r s t = c) :
    (S = 0 ∧ T = 0) ∨ (r = 0 ∧ s = 0 ∧ t = 0) := by
  have h0 := H 0
  have h1 := H 1
  have h2 := H (-1)
  have h3 := H 2
  have h4 := H (-2)
  have h5 := H 3
  have h6 := H (-3)
  norm_num [detDir, dir1, dir2, dir3] at h0 h1 h2 h3 h4 h5 h6
  have p0 : r * S = 0 := by
    have q : (128690809194907749260943745295155200 : k) * (r * S) = 0 := by
      linear_combination 68928527780094115744102785260 * h0 - 68944902980006810251328271465 * h1 + 4548262191281345834730135 * h2 + 12005675263925425786758426 * h3 - 57472695253888600599654 * h4 - 120701852030448156705511 * h5 - 562995227927638697191 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  have p1 : r * T = 0 := by
    have q : (514763236779630997043774981180620800 : k) * (r * T) = 0 := by
      linear_combination -19255411158190584682550995087220 * h0 + 19260142181472828659172843319455 * h1 - 966960273890726981893941345 * h2 - 3804002761476524353532713782 * h3 - 764317844523647732224182 * h4 + 39772264112610312315182737 * h5 + 931806855188048995464337 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  have p2 : s * S = 0 := by
    have q : (85793872796605166173962496863436800 : k) * (s * S) = 0 := by
      linear_combination -88175407197631087504206028520860 * h0 + 88175143280256405536312279164365 * h1 - 4693164991923197201331350835 * h2 + 4893066161066544979161679614 * h3 + 88846600575924034166189694 * h4 - 22869945356781098111040829 * h5 - 1960449680522820136121149 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  have p3 : s * T = 0 := by
    have q : (28597957598868388724654165621145600 : k) * (s * T) = 0 := by
      linear_combination 2670766019758688697117886028312020 * h0 - 2670733697093974016198423935286055 * h1 + 131960395216506517449692726745 * h2 - 162665605722689706074925335418 * h3 - 2358381113788505343648643578 * h4 + 688942260397176573795663223 * h5 + 51984644893597932992563063 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  have p4 : t * S = 0 := by
    have q : (57195915197736777449308331242291200 : k) * (t * S) = 0 := by
      linear_combination 134357244654889571272606825911460 * h0 - 134349729638098965267817038230115 * h1 + 9067172347954051459271817885 * h2 - 16470560676964207299552669474 * h3 - 180715443607737908459081634 * h4 + 64978911173532411001644019 * h5 + 4108070838356547950607859 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  have p5 : t * T = 0 := by
    have q : (21448468199151291543490624215859200 : k) * (t * T) = 0 := by
      linear_combination -793659581388014244642204426517660 * h0 + 793583636079016934540548108401165 * h1 - 126892282785952085428022779635 * h2 + 201310062030191149821954252414 * h3 + 2388707730646664498481860094 * h4 - 807530575725139428321039229 * h5 - 53647401850487807774177149 * h6
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  by_cases hS : S = 0
  · by_cases hT : T = 0
    · exact Or.inl ⟨hS, hT⟩
    · exact Or.inr ⟨(mul_eq_zero.mp p1).resolve_right hT,
        (mul_eq_zero.mp p3).resolve_right hT, (mul_eq_zero.mp p5).resolve_right hT⟩
  · exact Or.inr ⟨(mul_eq_zero.mp p0).resolve_right hS,
      (mul_eq_zero.mp p2).resolve_right hS, (mul_eq_zero.mp p4).resolve_right hS⟩

end AffineSectionAudit

namespace AffineSectionAudit

theorem tangent_nonzero {k : Type*} [Field k] (O A B : Fin 3 → k)
    (hinj : Function.Injective (fun u : Fin 2 → k => fun i => O i + A i * u 0 + B i * u 1))
    (u v : k) (hx : A 0 * u + B 0 * v = -1) :
    ¬ (A 1 * B 0 - B 1 * A 0 = 0 ∧ A 2 * B 0 - B 2 * A 0 = 0) := by
  rintro ⟨hy, hz⟩
  have eqv : (![B 0, -A 0] : Fin 2 → k) = 0 := by
    apply hinj
    funext i
    fin_cases i
    · simp
      ring
    · simp
      linear_combination hy
    · simp
      linear_combination hz
  have hB : B 0 = 0 := by simpa using congrFun eqv 0
  have hA : A 0 = 0 := by simpa using congrFun eqv 1
  simp [hA, hB] at hx

theorem output_minors {k : Type*} [Field k] (c d : k) (U V : Fin 3 → k)
    (hsurj : Function.Surjective (fun x : Fin 3 → k =>
      (c + U 0 * x 0 + U 1 * x 1 + U 2 * x 2,
       d + V 0 * x 0 + V 1 * x 1 + V 2 * x 2))) :
    ¬ (U 0 * V 1 - U 1 * V 0 = 0 ∧ U 0 * V 2 - U 2 * V 0 = 0 ∧
       U 1 * V 2 - U 2 * V 1 = 0) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨x, hx⟩ := hsurj (c+1,d)
  obtain ⟨y, hy⟩ := hsurj (c,d+1)
  have hxU : U 0 * x 0 + U 1 * x 1 + U 2 * x 2 = 1 := by
    have H := congrArg Prod.fst hx
    dsimp at H
    linear_combination H
  have hxV : V 0 * x 0 + V 1 * x 1 + V 2 * x 2 = 0 := by
    have H := congrArg Prod.snd hx
    dsimp at H
    linear_combination H
  have hyU : U 0 * y 0 + U 1 * y 1 + U 2 * y 2 = 0 := by
    have H := congrArg Prod.fst hy
    dsimp at H
    linear_combination H
  have hyV : V 0 * y 0 + V 1 * y 1 + V 2 * y 2 = 1 := by
    have H := congrArg Prod.snd hy
    dsimp at H
    linear_combination H
  have hh :
      (U 0 * x 0 + U 1 * x 1 + U 2 * x 2) * (V 0 * y 0 + V 1 * y 1 + V 2 * y 2)
        - (U 0 * y 0 + U 1 * y 1 + U 2 * y 2) * (V 0 * x 0 + V 1 * x 1 + V 2 * x 2) = 0 := by
    linear_combination (x 0 * y 1 - x 1 * y 0) * h01 + (x 0 * y 2 - x 2 * y 0) * h02 +
      (x 1 * y 2 - x 2 * y 1) * h12
  simp [hxU,hxV,hyU,hyV] at hh

end AffineSectionAudit
namespace AffineSectionAudit

variable {k : Type*} [Field k]

private theorem dir1_lin (x y z a b c d e f l m : k) :
    dir1 x y z (a*l+d*m) (b*l+e*m) (c*l+f*m) =
    l*dir1 x y z a b c + m*dir1 x y z d e f := by
  unfold dir1
  ring

private theorem dir2_lin (x y z a b c d e f l m : k) :
    dir2 x y z (a*l+d*m) (b*l+e*m) (c*l+f*m) =
    l*dir2 x y z a b c + m*dir2 x y z d e f := by
  unfold dir2
  ring

private theorem dir3_lin (x y z a b c d e f l m : k) :
    dir3 x y z (a*l+d*m) (b*l+e*m) (c*l+f*m) =
    l*dir3 x y z a b c + m*dir3 x y z d e f := by
  unfold dir3
  ring

private theorem transport (x y z a b c d e f l m n o r s t : k) :
    detDir x y z (a*l+d*m) (b*l+e*m) (c*l+f*m)
      (a*n+d*o) (b*n+e*o) (c*n+f*o) r s t =
    (l*o-m*n) * detDir x y z a b c d e f r s t := by
  simp only [detDir, dir1_lin, dir2_lin, dir3_lin]
  ring

end AffineSectionAudit
namespace AffineSectionAudit

open MvPolynomial
variable {R : Type*} [CommRing R]

def curve1 (x y z : R) : R :=
  let h := 1+2*x*y
  h^3*z + 4*y^2*h*(2+3*x*y)

def curve2 (x y z : R) : R :=
  let h := 1+2*x*y
  y + 3*x*h^2*z + 12*x*y^2*(2+3*x*y)

def curve3 (x y z : R) : R := -x+3*x^2*y+x^3*z

variable {k : Type*} [Field k] [CharZero k]

noncomputable def Gmap : Fin 3 → MvPolynomial (Fin 3) k :=
  ![curve1 (X 0) (X 1) (X 2), curve2 (X 0) (X 1) (X 2), curve3 (X 0) (X 1) (X 2)]

noncomputable def pullMap (S : Fin 3 → MvPolynomial (Fin 2) k) (U : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 2) k :=
  bind₁ (fun i => bind₁ S (Gmap i)) U

noncomputable def jac2 (U V : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V

private theorem poly_dirs (a : Fin 2 → k) (i : Fin 2) (X Y Z : MvPolynomial (Fin 2) k) :
    let E := eval a
    E (pderiv i (curve1 X Y Z)) = dir1 (E X) (E Y) (E Z)
      (E (pderiv i X)) (E (pderiv i Y)) (E (pderiv i Z)) ∧
    E (pderiv i (curve2 X Y Z)) = dir2 (E X) (E Y) (E Z)
      (E (pderiv i X)) (E (pderiv i Y)) (E (pderiv i Z)) ∧
    E (pderiv i (curve3 X Y Z)) = dir3 (E X) (E Y) (E Z)
      (E (pderiv i X)) (E (pderiv i Y)) (E (pderiv i Z)) := by
  classical
  have pnum (n : ℕ) [n.AtLeastTwo] :
      pderiv i (ofNat(n) : MvPolynomial (Fin 2) k) = 0 := (pderiv i).map_natCast n
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [dir1, dir2, dir3, curve1, curve2, curve3, pderiv_mul, pderiv_pow, pnum] <;> ring

private theorem proj_det (u0 u1 u2 u3 v0 v1 v2 v3 : k) (f g h : MvPolynomial (Fin 2) k) :
    jac2 (C u0+C u1*f+C u2*g+C u3*h) (C v0+C v1*f+C v2*g+C v3*h) =
      C (u1*v2-u2*v1)*jac2 f g + C (u1*v3-u3*v1)*jac2 f h +
      C (u2*v3-u3*v2)*jac2 g h := by
  simp only [jac2, map_add, map_sub, map_mul, pderiv_C_mul, pderiv_C, zero_add]
  ring

theorem eval_jacobian (S : Fin 3 → MvPolynomial (Fin 2) k) (U V : MvPolynomial (Fin 3) k)
    (u0 u1 u2 u3 v0 v1 v2 v3 : k)
    (hU : U = C u0+C u1*X 0+C u2*X 1+C u3*X 2)
    (hV : V = C v0+C v1*X 0+C v2*X 1+C v3*X 2)
    (a : Fin 2 → k) :
    let E := eval a
    E (jac2 (pullMap S U) (pullMap S V)) =
      detDir (E (S 0)) (E (S 1)) (E (S 2))
        (E (pderiv 0 (S 0))) (E (pderiv 0 (S 1))) (E (pderiv 0 (S 2)))
        (E (pderiv 1 (S 0))) (E (pderiv 1 (S 1))) (E (pderiv 1 (S 2)))
        (u1*v2-u2*v1) (u1*v3-u3*v1) (u2*v3-u3*v2) := by
  classical
  let f := curve1 (S 0) (S 1) (S 2)
  let g := curve2 (S 0) (S 1) (S 2)
  let h := curve3 (S 0) (S 1) (S 2)
  have bindnum (T : Fin 3 → MvPolynomial (Fin 2) k) (n : ℕ) [n.AtLeastTwo] :
      bind₁ T (ofNat(n) : MvPolynomial (Fin 3) k) = ofNat(n) := map_natCast _ n
  have lift_aff (v : MvPolynomial (Fin 3) k) (a0 a1 a2 a3 : k)
      (hv : v = C a0+C a1*X 0+C a2*X 1+C a3*X 2) :
      pullMap S v = C a0+C a1*f+C a2*g+C a3*h := by
    rw [hv]
    simp [pullMap, Gmap, f, g, h, curve1, curve2, curve3, bind₁_X_right, bind₁_C_right, bindnum]
  dsimp only
  rw [lift_aff U u0 u1 u2 u3 hU, lift_aff V v0 v1 v2 v3 hV, proj_det]
  obtain ⟨h1x,h2x,h3x⟩ := poly_dirs a 0 (S 0) (S 1) (S 2)
  obtain ⟨h1y,h2y,h3y⟩ := poly_dirs a 1 (S 0) (S 1) (S 2)
  simp only [jac2, f, g, h, map_add, map_sub, map_mul, eval_C,
    h1x, h1y, h2x, h2y, h3x, h3y, detDir]

end AffineSectionAudit

open MvPolynomial AffineSectionAudit

theorem Conjectures.PlanarJacobian.AffineSectionAudit : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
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
    ∀ (S : Fin 3 → A) (U V : A3),
      (∀ i, (S i).totalDegree ≤ 1) →
      Function.Injective (fun a : Fin 2 → k => fun i => MvPolynomial.eval a (S i)) →
      (∃ a : Fin 2 → k, (fun i => MvPolynomial.eval a (S i)) = (![1, 0, 1] : Fin 3 → k)) →
      (∃ b : Fin 2 → k, (fun i => MvPolynomial.eval b (S i)) = (![0, 3, -71] : Fin 3 → k)) →
      U.totalDegree ≤ 1 → V.totalDegree ≤ 1 →
      Function.Surjective (fun a : Fin 3 → k => (MvPolynomial.eval a U, MvPolynomial.eval a V)) →
      ∀ c : k, J (pull S U) (pull S V) ≠ MvPolynomial.C c) := by
  classical
  intro k _ _ A J A3 X3 x3 y3 z3 h3 G pull S U V hdS hinj ha hb hdU hdV hsur c hbad
  choose O B D hS using fun i => aff2_repr (S i) (hdS i)
  obtain ⟨u0, u1, u2, u3, hU⟩ := aff_repr U hdU
  obtain ⟨v0, v1, v2, v3, hV⟩ := aff_repr V hdV
  have E (p : Fin 2 → k) (i : Fin 3) :
      eval p (S i) = O i + B i * p 0 + D i * p 1 := by
    simp [hS]
  have E0 (p : Fin 2 → k) (i : Fin 3) : eval p (pderiv 0 (S i)) = B i := by
    simp [hS, pderiv_X]
  have E1 (p : Fin 2 → k) (i : Fin 3) : eval p (pderiv 1 (S i)) = D i := by
    simp [hS, pderiv_X]
  have hinj' : Function.Injective
      (fun p : Fin 2 → k => fun i => O i + B i * p 0 + D i * p 1) := by
    simpa only [E] using hinj
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let s := b 0 - a 0
  let t := b 1 - a 1
  have at_a (i : Fin 3) :
      O i + B i * a 0 + D i * a 1 = (![1,0,1] : Fin 3 → k) i := by
    simpa only [E] using congrFun ha i
  have at_b (i : Fin 3) :
      O i + B i * b 0 + D i * b 1 = (![0,3,-71] : Fin 3 → k) i := by
    simpa only [E] using congrFun hb i
  have hdiff (i : Fin 3) : B i * s + D i * t =
      (![0,3,-71] : Fin 3 → k) i - (![1,0,1] : Fin 3 → k) i := by
    dsimp only [s,t]
    linear_combination at_b i - at_a i
  have hdx : B 0*s+D 0*t = -1 := by simpa using hdiff 0
  have hdy : B 1*s+D 1*t = 3 := by simpa using hdiff 1
  have hdz : B 2*s+D 2*t = -72 := by convert hdiff 2 using 1 <;> norm_num
  let l (w : k) : Fin 2 → k := ![a 0+s*w,a 1+t*w]
  have line (w : k) (i : Fin 3) :
      eval (l w) (S i) = (![1,0,1] : Fin 3 → k) i +
        ((![0,3,-71] : Fin 3 → k) i - (![1,0,1] : Fin 3 → k) i) * w := by
    rw [E, ← hdiff, ← at_a]
    simp [l]
    ring
  have lx (w : k) : eval (l w) (S 0) = 1-w := by
    simpa [sub_eq_add_neg] using line w 0
  have ly (w : k) : eval (l w) (S 1) = 3*w := by simpa using line w 1
  have lz (w : k) : eval (l w) (S 2) = 1-72*w := by
    convert line w 2 using 1 <;> norm_num <;> ring
  let r := u1*v2-u2*v1
  let q := u1*v3-u3*v1
  let p := u2*v3-u3*v2
  let y := B 1*D 0 - D 1*B 0
  let z := B 2*D 0 - D 2*B 0
  have hscale : s*(-B 0) - t*D 0 = 1 := by linear_combination -hdx
  have z0 : B 0*D 0 + D 0*(-B 0) = 0 := by ring
  have z1 : B 1*D 0 + D 1*(-B 0) = y := by dsimp [y]; ring
  have z2 : B 2*D 0 + D 2*(-B 0) = z := by dsimp [z]; ring
  have input_nonzero := tangent_nonzero O B D hinj' s t hdx
  have hsur' : Function.Surjective (fun a : Fin 3 → k =>
      (u0 + u1*a 0 + u2*a 1 + u3*a 2, v0 + v1*a 0 + v2*a 1 + v3*a 2)) := by
    simpa only [hU,hV,map_add,map_mul,eval_C,eval_X] using hsur
  have hh : ∀ w : k, detDir (1-w) (3*w) (1-72*w) (-1) 3 (-72) 0 y z r q p = c := by
    intro w
    have tr := transport (1-w) (3*w) (1-72*w) (B 0) (B 1) (B 2) (D 0) (D 1) (D 2) s t (D 0) (-B 0) r q p
    rw [hdx,hdy,hdz,z0,z1,z2,hscale,one_mul] at tr
    rw [tr]
    have ej := eval_jacobian S U V u0 u1 u2 u3 v0 v1 v2 v3 hU hV (l w)
    change eval (l w) (jac2 (pullMap S U) (pullMap S V)) = _ at ej
    change jac2 (pullMap S U) (pullMap S V) = C c at hbad
    rw [hbad, eval_C] at ej
    simpa only [lx, ly, lz, E0, E1, r, q, p] using ej.symm
  rcases line_cert y z r q p c hh with hz | hout
  · exact input_nonzero hz
  · have H := output_minors u0 v0 (![u1,u2,u3] : Fin 3 → k) (![v1,v2,v3] : Fin 3 → k) hsur'
    exact H hout
