import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Polynomial.SpecificDegree

open Polynomial

private lemma smallIrr (x : Zsqrtd (-4)) (h1 : 1 < x.norm) (h2 : x.norm < 9) :
    Irreducible x := by
  have step (u : Zsqrtd (-4)) (hu : ¬IsUnit u) (hz : u.norm ≠ 0) : 3 ≤ u.norm := by
    rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-4:ℤ)≤0)] at hu
    rw [Zsqrtd.norm_def] at hu hz ⊢
    by_cases h : u.im = 0
    · rw [h] at hu hz ⊢
      by_cases he : u.re ≤ -2
      · nlinarith
      by_cases he' : 2 ≤ u.re
      · nlinarith
      have hv : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
      rcases hv with hv|hv|hv <;> rw [hv] at hu hz <;> norm_num at *
    · have h3 : 1 ≤ u.im^2 := by linarith [sq_pos_of_ne_zero h]
      nlinarith [sq_nonneg u.re]
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-4:ℤ)≤0)]
    omega
  · intro a b he
    rw [he,Zsqrtd.norm_mul] at h1 h2
    by_contra! h
    have ha := step a h.1 (by intro hz; simp [hz] at h1)
    have hb := step b h.2 (by intro hz; simp [hz] at h1)
    nlinarith

theorem Conjectures.Goldbach.AgfPolyConductorZtwoiGaussLemmaFailure : (by
  classical
  exact
    let w : Zsqrtd (-4) := ⟨0, 1⟩
    let p : Polynomial (Zsqrtd (-4)) := Polynomial.X ^ 2 + 1
    let q₁ : Polynomial (Zsqrtd (-4)) := Polynomial.C 2 * Polynomial.X + Polynomial.C w
    let q₂ : Polynomial (Zsqrtd (-4)) := Polynomial.C 2 * Polynomial.X - Polynomial.C w
    Irreducible p ∧ Irreducible q₁ ∧ Irreducible q₂ ∧ q₁ * q₂ = Polynomial.C 4 * p) := by
  intro w p q₁ q₂
  let : NoZeroDivisors (Zsqrtd (-4)) := ⟨by
    intro a b e
    have hh := congrArg Zsqrtd.norm e
    simpa only [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-4:ℤ)<0)] using hh⟩
  let : IsDomain (Zsqrtd (-4)) := NoZeroDivisors.to_isDomain _
  have ht : (2 : Zsqrtd (-4)) ≠ 0 := by decide
  have hi : Irreducible (2 : Zsqrtd (-4)) := smallIrr _ (by decide) (by decide)
  have hrel : IsRelPrime 2 w := by
    rw [hi.isRelPrime_iff_not_dvd]
    rintro ⟨v,hv⟩
    have h := congrArg Zsqrtd.im hv
    change 1 = 2*v.im+0*v.re at h
    omega
  refine ⟨?_,irreducible_C_mul_X_add_C ht hrel,?_,?_⟩
  · have hm : p.Monic := by unfold p; monicity!
    have hd : p.natDegree = 2 := by unfold p; compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
      roots_eq_zero_iff_not_isRoot hm.ne_zero]
    intro x hx
    have he : x*x+1=0 := by simpa [p,IsRoot,pow_two] using hx
    have hr : x.re*x.re+(-4)*x.im*x.im+1=0 := congrArg Zsqrtd.re he
    have hs : x.re*x.im+x.im*x.re=0 := by simpa using congrArg Zsqrtd.im he
    have hz : x.re*x.im=0 := by linarith
    rcases mul_eq_zero.mp hz with h|h <;> rw [h] at hr
    · have : 4*(x.im*x.im) = 1 := by linarith
      omega
    · nlinarith [sq_nonneg x.re]
  · unfold q₂
    rw [sub_eq_add_neg,← map_neg]
    exact irreducible_C_mul_X_add_C ht (hi.isRelPrime_iff_not_dvd.mpr
      (by rw [dvd_neg]; exact hi.isRelPrime_iff_not_dvd.mp hrel))
  · have hw : C w*C w = -(C 4) := by rw [← map_mul,← map_neg]; rfl
    calc
      _ = C 2*C 2*X^2 - C w*C w := by unfold q₁ q₂; ring
      _ = _ := by rw [hw,← map_mul,show (2 : Zsqrtd (-4))*2=4 by decide]; unfold p; ring
