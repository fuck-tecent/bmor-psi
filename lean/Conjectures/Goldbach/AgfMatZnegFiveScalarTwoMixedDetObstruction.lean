import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma primeOddFive (p : Zsqrtd (-5)) (hp : Prime p) : Odd (p.re + p.im) := by
  have hn := (mt (Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ)<0) p).mp hp.ne_zero)
  have no : ¬ p ∣ (2 : Zsqrtd (-5)) := by
    intro hd
    have ha : p.norm ∣ 4 := by
      obtain ⟨t,ht⟩ := hd
      exact ⟨t.norm,by rw [← Zsqrtd.norm_mul,← ht]; rfl⟩
    have hb : p.norm ∣ 6 := by
      have hh : p ∣ (⟨1,1⟩ : Zsqrtd (-5)) * ⟨1,-1⟩ := hd.trans ⟨3,by decide⟩
      rcases hp.dvd_or_dvd hh with ⟨v,hv⟩|⟨v,hv⟩ <;>
        exact ⟨v.norm,by rw [← Zsqrtd.norm_mul,← hv]; rfl⟩
    have hle := Int.le_of_dvd (show (0:ℤ) < 6-4 by decide) (dvd_sub hb ha)
    have hne := mt (Zsqrtd.norm_eq_one_iff' (by decide : (-5:ℤ)≤0) p).mp hp.not_isUnit
    have he : p.norm = 2 := by
      have := Zsqrtd.norm_nonneg (by decide : (-5:ℤ)≤0) p
      omega
    rw [Zsqrtd.norm_def] at he
    have h0 : p.im = 0 := by
      by_contra hm
      have : 1 ≤ p.im*p.im := by nlinarith [sq_pos_of_ne_zero hm]
      nlinarith [sq_nonneg p.re]
    rw [h0] at he
    rcases le_or_gt p.re 1 with h|h
    · rcases le_or_gt (-1) p.re with h'|h' <;> nlinarith
    · nlinarith
  by_contra ho
  have h : 2 ∣ p.re + p.im := by
    refine ⟨(p.re+p.im)/2,?_⟩
    by_contra he
    apply ho
    exact ⟨(p.re+p.im)/2,by omega⟩
  obtain ⟨k,hk⟩ := h
  let z : Zsqrtd (-5) := ⟨1,1⟩
  let q : Zsqrtd (-5) := ⟨k-3*p.im,k⟩
  have he : p*z = 2*q := by
    ext
    · change p.re * 1 + (-5)*p.im*1 = 2*(k-3*p.im)+(-5)*0*k
      omega
    · change p.re * 1 + p.im*1 = 2*k+0*(k-3*p.im)
      omega
  obtain ⟨r,hr⟩ := (hp.dvd_or_dvd (show p ∣ 2*q from ⟨z,he.symm⟩)).resolve_left no
  have hh := congrArg Zsqrtd.norm he
  rw [hr,Zsqrtd.norm_mul,Zsqrtd.norm_mul,Zsqrtd.norm_mul] at hh
  have h1 : (6:ℤ) = 4*r.norm := by
    apply mul_left_cancel₀ hn
    change p.norm * 6 = 4 * (p.norm * r.norm) at hh
    rw [hh]; ring
  omega

theorem Conjectures.Goldbach.AgfMatZnegFiveScalarTwoMixedDetObstruction : (by
  classical
  exact ∀ X Y : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)),
    X + Y = (2 : Zsqrtd (-5)) • (1 : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) →
    Prime X.det →
    Odd (Y.det.re + Y.det.im)) := by
  intro X Y h hp
  obtain ⟨k,hk⟩ := primeOddFive _ hp
  have he : Y = (2 : Zsqrtd (-5)) • (1 : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5))) - X :=
    eq_sub_of_add_eq (add_comm X Y ▸ h)
  let t := 2 - X 0 0 - X 1 1
  have hd : Y.det = X.det + (t+t) := by
    rw [he,Matrix.det_fin_two,Matrix.det_fin_two]
    simp [Matrix.smul_apply,t]
    ring
  rw [hd]
  exact ⟨k+t.re+t.im,by simp; omega⟩
