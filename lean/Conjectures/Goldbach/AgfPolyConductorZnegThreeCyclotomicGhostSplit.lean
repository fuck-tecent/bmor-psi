import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Polynomial.SpecificDegree

import Mathlib.Algebra.QuadraticAlgebra.Basic

open Polynomial


private lemma noCubeRoot (x : Zsqrtd (-3)) : x*x+x+1 ≠ 0 := by
  intro e
  have hi : x.re*x.im+x.im*x.re+x.im=0 := by simpa using congrArg Zsqrtd.im e
  have hr : x.re*x.re+(-3)*x.im*x.im+x.re+1=0 := congrArg Zsqrtd.re e
  have hz : (2*x.re+1)*x.im=0 := by linarith
  have h := (mul_eq_zero.mp hz).resolve_left (by omega)
  rw [h] at hr
  nlinarith [sq_nonneg (2*x.re+1)]

theorem Conjectures.Goldbach.AgfPolyConductorZnegThreeCyclotomicGhostSplit : (by
  classical
  exact
    let g : Polynomial (Zsqrtd (-3)) := Polynomial.X ^ 2 - Polynomial.X + 1
    let h : Polynomial (Zsqrtd (-3)) := Polynomial.X ^ 2 + Polynomial.X + 1
    let G : Polynomial (QuadraticAlgebra ℤ (-1) (-1)) := Polynomial.X ^ 2 - Polynomial.X + 1
    let H : Polynomial (QuadraticAlgebra ℤ (-1) (-1)) := Polynomial.X ^ 2 + Polynomial.X + 1
    Irreducible g ∧ Irreducible h ∧
    g + h = Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 ∧
    ¬ Irreducible G ∧ ¬ Irreducible H) := by
  intro g h G H
  let : NoZeroDivisors (Zsqrtd (-3)) := ⟨by
    intro a b e
    have hh := congrArg Zsqrtd.norm e
    simpa only [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-3:ℤ)<0)] using hh⟩
  let : IsDomain (Zsqrtd (-3)) := NoZeroDivisors.to_isDomain _
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm : g.Monic := by unfold g; monicity!
    have hd : g.natDegree = 2 := by unfold g; compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
      roots_eq_zero_iff_not_isRoot hm.ne_zero]
    intro x hx
    exact noCubeRoot (-x) (by simpa [IsRoot,g,pow_two,sub_eq_add_neg] using hx)
  · have hm : h.Monic := by unfold h; monicity!
    have hd : h.natDegree = 2 := by unfold h; compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
      roots_eq_zero_iff_not_isRoot hm.ne_zero]
    intro x hx
    exact noCubeRoot x (by simpa [IsRoot,h,pow_two] using hx)
  · unfold g h
    rw [map_ofNat]
    ring
  · let a : QuadraticAlgebra ℤ (-1) (-1) := ⟨0,1⟩
    let b : QuadraticAlgebra ℤ (-1) (-1) := ⟨-1,-1⟩
    have he : G = (X+C a)*(X+C b) := by
      have hs : a+b = -1 := rfl
      have hp : a*b = 1 := rfl
      symm
      calc
        _ = X^2 + (C a+C b)*X+C a*C b := by ring
        _ = G := by rw [← map_add,← map_mul,hs,hp,map_neg,map_one]; unfold G; ring
    intro hi
    exact not_isUnit_X_add_C b ((hi.isUnit_or_isUnit he).resolve_left (not_isUnit_X_add_C a))
  · let a : QuadraticAlgebra ℤ (-1) (-1) := ⟨0,-1⟩
    let b : QuadraticAlgebra ℤ (-1) (-1) := ⟨1,1⟩
    have he : H = (X+C a)*(X+C b) := by
      have hs : a+b = 1 := rfl
      have hp : a*b = 1 := rfl
      symm
      calc
        _ = X^2 + (C a+C b)*X+C a*C b := by ring
        _ = H := by rw [← map_add,← map_mul,hs,hp,map_one]; unfold H; ring
    intro hi
    exact not_isUnit_X_add_C b ((hi.isUnit_or_isUnit he).resolve_left (not_isUnit_X_add_C a))
