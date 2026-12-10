import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

open Polynomial

namespace ParshinThickness.Plane

variable {R : Type*} [CommRing R]

noncomputable def branchPolynomial (b c : R) : R[X] := X^2 + (C (-b) * X + C c)

private theorem monic_branchPolynomial (b c : R) : (branchPolynomial b c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_linear_lt)

noncomputable def branchPair (b c : R) : StandardEtalePair R where
  f := branchPolynomial b c
  monic_f := monic_branchPolynomial b c
  g := (branchPolynomial b c).derivative
  cond := ⟨1,0,1,by ring⟩

abbrev BranchRing (b c : R) := (branchPair b c).Ring

theorem eval_branch {S : Type*} [CommRing S] [Algebra R S] (b c : R) (t : S) :
    aeval t (branchPolynomial b c) = t^2 - algebraMap R S b * t + algebraMap R S c := by
  simp [branchPolynomial]; ring

theorem eval_branch_deriv {S : Type*} [CommRing S] [Algebra R S] (b c : R) (t : S) :
    aeval t (branchPolynomial b c).derivative = 2*t - algebraMap R S b := by
  simp [branchPolynomial, derivative_mul]; ring

theorem branch_pair_etale (b c : R) : Algebra.Etale R (BranchRing b c) := inferInstance

theorem branch_root (b c : R) : (branchPair b c).X ^ 2 -
    algebraMap R _ b * (branchPair b c).X + algebraMap R _ c = 0 := by
  rw [← eval_branch]
  exact (branchPair b c).hasMap_X.1

theorem branch_transverse (b c : R) :
    IsUnit (algebraMap R _ b - 2*(branchPair b c).X) := by
  have h : IsUnit (2*(branchPair b c).X - algebraMap R _ b) := by
    rw [← eval_branch_deriv b c]
    exact (branchPair b c).hasMap_X.2
  simpa only [neg_sub] using h.neg

/-- Factor a quadratic form exactly, even when b,c themselves are
functions of the variables.  Both factors have independent linear terms
at the origin, as witnessed by branch_transverse. -/
theorem branch_factor (b c : R) (x y : BranchRing b c) :
    x^2 + algebraMap R _ b*x*y + algebraMap R _ c*y^2 =
      (x + (branchPair b c).X*y) * (x + (algebraMap R _ b - (branchPair b c).X)*y) := by
  linear_combination y^2 * branch_root b c

theorem branch_point {k : Type*} [Field k] [IsAlgClosed k] [Algebra R k] (b c : R)
    (disc : (algebraMap R k b)^2 - 4*algebraMap R k c ≠ 0) :
    Nonempty (BranchRing b c →ₐ[R] k) := by
  let b₀ := algebraMap R k b
  let c₀ := algebraMap R k c
  have hd : (branchPolynomial b₀ c₀).degree = 2 := by
    simpa [branchPolynomial, add_assoc] using (degree_quadratic (a := (1 : k)) (b := -b₀) (c := c₀) one_ne_zero)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (branchPolynomial b₀ c₀) (by rw [hd]; decide)
  have hr : t^2-b₀*t+c₀ = 0 := by
    simpa [Polynomial.IsRoot, branchPolynomial, sub_eq_add_neg, add_assoc] using ht
  have hs : 2*t - b₀ ≠ 0 := by
    intro h
    apply disc
    change b₀^2-4*c₀ = 0
    linear_combination (2*t-b₀)*h - 4*hr
  refine ⟨(branchPair b c).lift t ⟨?_, ?_⟩⟩
  · exact (eval_branch b c t).trans hr
  · exact (eval_branch_deriv b c t) ▸ isUnit_iff_ne_zero.mpr hs

end ParshinThickness.Plane
