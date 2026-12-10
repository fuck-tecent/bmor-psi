import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27Split
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneCritical
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial

namespace ParshinThickness.Plane

variable {R : Type} [CommRing R]

abbrev P3 (R : Type) [CommRing R] := MvPolynomial (Fin 3) R
noncomputable abbrev xx : P3 R := X 0
noncomputable abbrev yy : P3 R := X 1
noncomputable abbrev tt : P3 R := X 2

noncomputable def eqBranch (a b c : P3 R) := a*tt^2-b*tt+c
noncomputable def firstCoord : P3 R := xx+tt*yy
noncomputable def secondCoord (a b : P3 R) := a*xx+(b-a*tt)*yy

theorem factor_mod_relation (a b c : P3 R) :
    a*xx^2+b*xx*yy+c*yy^2 - firstCoord*secondCoord a b = eqBranch a b c*yy^2 := by
  unfold firstCoord secondCoord eqBranch
  ring

variable {k : Type} [Field k] [Algebra R k]

/-- A simple branch exists over a geometric point even if the leading
coefficient of the tangent quadratic vanishes there. -/
theorem exists_simple_branch [IsAlgClosed k] (a b c : k) (hd : b^2-4*a*c ≠ 0) :
    ∃ t : k, a*t^2-b*t+c = 0 ∧ 2*a*t-b ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by intro h; simp [h] at hd
    refine ⟨c/b,?_,by simpa using hb⟩
    field_simp
    ring
  · let p := Polynomial.C a * Polynomial.X^2 + Polynomial.C (-b) * Polynomial.X + Polynomial.C c
    have hp : p.degree = 2 := Polynomial.degree_quadratic ha
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p (by rw [hp]; decide)
    have h : a*t^2-b*t+c = 0 := by simpa [p, Polynomial.IsRoot,sub_eq_add_neg] using ht
    refine ⟨t,h,fun hs => hd ?_⟩
    linear_combination (2*a*t-b)*hs - 4*a*h

noncomputable def liftCoords (t : k) : Fin 3 → k := ![0,0,t]

/-- Jacobian after adjoining a branch variable and using the two branch
functions as the new plane coordinates. The given coefficients are pulled
back from the old plane and therefore have zero t-derivative. -/
theorem branch_jacobian (a b c : P3 R) (t : k)
    (ha : pderiv 2 a = 0) (hb : pderiv 2 b = 0) (hc : pderiv 2 c = 0) :
    let s := liftCoords t
    let rows : Fin 3 → P3 R := ![eqBranch a b c, firstCoord, secondCoord a b]
    (Matrix.of fun (i j : Fin 3) => aeval s (pderiv i (rows j))).det =
      -(2 * aeval s a * t - aeval s b)^2 := by
  dsimp only
  rw [Matrix.det_fin_three]
  simp [eqBranch,firstCoord,secondCoord,xx,yy,tt,liftCoords,MvPolynomial.pderiv_X,
    ha,hb,hc,Matrix.of_apply]
  ring

end ParshinThickness.Plane
