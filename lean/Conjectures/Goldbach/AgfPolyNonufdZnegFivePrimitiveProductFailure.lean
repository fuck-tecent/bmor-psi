import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

private lemma relSix (w : Zsqrtd (-5)) (hw : w.norm = 6) : IsRelPrime 2 w := by
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  have h4 : x.norm ∣ 4 := ⟨a.norm,by rw [← Zsqrtd.norm_mul,← ha]; rfl⟩
  have h6 : x.norm ∣ 6 := ⟨b.norm,by rw [← Zsqrtd.norm_mul,← hb,hw]⟩
  have h := Int.le_of_dvd (show (0:ℤ)<6-4 by decide) (dvd_sub h6 h4)
  rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-5:ℤ)≤0)]
  have h0 : x.norm ≠ 0 := by intro hu; simp [hu] at h4
  have hh := Zsqrtd.norm_nonneg (by decide : (-5:ℤ)≤0) x
  by_contra hx
  have he : x.norm = 2 := by omega
  rw [Zsqrtd.norm_def] at he
  have hi : x.im = 0 := by
    by_contra hm
    have : 1 ≤ x.im*x.im := by nlinarith [sq_pos_of_ne_zero hm]
    nlinarith [sq_nonneg x.re]
  rw [hi] at he
  rcases le_or_gt x.re 1 with h1|h1
  · rcases le_or_gt (-1) x.re with h'|h' <;> nlinarith
  · nlinarith

theorem Conjectures.Goldbach.AgfPolyNonufdZnegFivePrimitiveProductFailure : (by
  classical
  exact
    let w : Zsqrtd (-5) := ⟨1, 1⟩
    let wbar : Zsqrtd (-5) := ⟨1, -1⟩
    let g : Polynomial (Zsqrtd (-5)) := Polynomial.C 2 * Polynomial.X + Polynomial.C w
    let h : Polynomial (Zsqrtd (-5)) := Polynomial.C 2 * Polynomial.X + Polynomial.C wbar
    Irreducible g ∧ Irreducible h ∧
    g * h = Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3) ∧
    ¬ Irreducible (g + h)) := by
  intro w wbar g h
  let : NoZeroDivisors (Zsqrtd (-5)) := ⟨by
    intro a b e
    have hh := congrArg Zsqrtd.norm e
    simpa only [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ)<0)] using hh⟩
  let : IsDomain (Zsqrtd (-5)) := NoZeroDivisors.to_isDomain _
  have ht : (2 : Zsqrtd (-5)) ≠ 0 := by decide
  have hadd : C w + C wbar = C 2 := by rw [← map_add]; rfl
  have hmul : C w * C wbar = C 2 * C 3 := by rw [← map_mul,← map_mul]; rfl
  refine ⟨irreducible_C_mul_X_add_C ht (relSix w rfl),
    irreducible_C_mul_X_add_C ht (relSix wbar rfl),?_,?_⟩
  · calc
      g*h = C 2*C 2*X^2+C 2*X*(C w+C wbar)+C w*C wbar := by unfold g h; ring
      _ = _ := by rw [hadd,hmul]; ring
  · intro hi
    have he : g+h = C 2*(C 2*X+1) := by
      unfold g h
      calc
        _ = C 2*X+C 2*X+(C w+C wbar) := by ring
        _ = _ := by rw [hadd,map_ofNat]; ring
    rcases hi.isUnit_or_isUnit he with hu|hu
    · rw [isUnit_C,← Zsqrtd.norm_eq_one_iff' (by decide : (-5:ℤ)≤0)] at hu
      exact (by decide : (2 : Zsqrtd (-5)).norm ≠ 1) hu
    · have hu' := hu.map (evalRingHom (1 : Zsqrtd (-5)))
      simp only [coe_evalRingHom,eval_add,eval_mul,eval_C,eval_X,eval_one,mul_one] at hu'
      rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-5:ℤ)≤0)] at hu'
      exact (by decide : (2+1 : Zsqrtd (-5)).norm ≠ 1) hu'
