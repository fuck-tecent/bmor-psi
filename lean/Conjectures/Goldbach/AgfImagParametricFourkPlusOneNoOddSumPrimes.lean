import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma primeOddOrder (m : ℤ) (hm : 1 ≤ m) (p : Zsqrtd (-(4*m+1))) (hp : Prime p) : Odd (p.re + p.im) := by
  have hn := (mt (Zsqrtd.norm_eq_zero_iff (by omega : (-(4*m+1):ℤ)<0) p).mp hp.ne_zero)
  have ht : (2 : Zsqrtd (-(4*m+1))).norm = 4 := by
    change 2*2- (-(4*m+1))*0*0 = (4:ℤ)
    ring
  have no : ¬ p ∣ (2 : Zsqrtd (-(4*m+1))) := by
    intro hd
    have ha : p.norm ∣ 4 := by
      obtain ⟨t,ht'⟩ := hd
      exact ⟨t.norm,by rw [← Zsqrtd.norm_mul,← ht']; exact ht.symm⟩
    have hb : p.norm ∣ 4*m+2 := by
      have hh : p ∣ (⟨1,1⟩ : Zsqrtd (-(4*m+1))) * ⟨1,-1⟩ := by
        refine hd.trans ⟨⟨2*m+1,0⟩,?_⟩
        rw [show (2 : Zsqrtd (-(4*m+1))) = ⟨2,0⟩ by rfl]
        ext <;> simp <;> ring
      rcases hp.dvd_or_dvd hh with ⟨v,hv⟩|⟨v,hv⟩ <;>
        exact ⟨v.norm,by rw [← Zsqrtd.norm_mul,← hv,Zsqrtd.norm_def]; norm_num; ring⟩
    have ht2 : p.norm ∣ 2 := by
      convert dvd_sub hb (dvd_mul_of_dvd_left ha m) using 1
      ring
    have hle := Int.le_of_dvd (show (0:ℤ)<2 by decide) ht2
    have hne := mt (Zsqrtd.norm_eq_one_iff' (by omega : (-(4*m+1):ℤ)≤0) p).mp hp.not_isUnit
    have he : p.norm = 2 := by
      have := Zsqrtd.norm_nonneg (by omega : (-(4*m+1):ℤ)≤0) p
      omega
    rw [Zsqrtd.norm_def] at he
    have h0 : p.im = 0 := by
      by_contra hm
      have : 1 ≤ p.im*p.im := by nlinarith [sq_pos_of_ne_zero hm]
      nlinarith [sq_nonneg p.re, mul_le_mul_of_nonneg_left this (show 0 ≤ 4*m+1 by omega)]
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
  let z : Zsqrtd (-(4*m+1)) := ⟨1,1⟩
  let q : Zsqrtd (-(4*m+1)) := ⟨k-(2*m+1)*p.im,k⟩
  have he : p*z = 2*q := by
    ext
    · change p.re * 1 + (-(4*m+1))*p.im*1 = 2*(k-(2*m+1)*p.im)+(-(4*m+1))*0*k
      linarith
    · change p.re * 1 + p.im*1 = 2*k+0*(k-(2*m+1)*p.im)
      linarith
  obtain ⟨r,hr⟩ := (hp.dvd_or_dvd (show p ∣ 2*q from ⟨z,he.symm⟩)).resolve_left no
  have hh := congrArg Zsqrtd.norm he
  rw [hr,Zsqrtd.norm_mul,Zsqrtd.norm_mul,Zsqrtd.norm_mul] at hh
  have h1 : 4*m+2 = 4*r.norm := by
    apply mul_left_cancel₀ hn
    have hz : z.norm = 4*m+2 := by simp [z,Zsqrtd.norm_def]; ring
    rw [ht,hz] at hh
    rw [hh]; ring
  omega

theorem Conjectures.Goldbach.AgfImagParametricFourkPlusOneNoOddSumPrimes : (by
  classical
  exact ∀ k : ℕ, 1 ≤ k →
    (∀ π : Zsqrtd (-(4 * (k : ℤ) + 1)), Prime π → Odd (π.re + π.im)) ∧
    (∀ z : Zsqrtd (-(4 * (k : ℤ) + 1)), Odd (z.re + z.im) →
      ¬ ∃ p q : Zsqrtd (-(4 * (k : ℤ) + 1)), Prime p ∧ Prime q ∧ p + q = z)) := by
  intro k hk
  have h := primeOddOrder (k:ℤ) (by omega)
  refine ⟨h,?_⟩
  rintro z hz ⟨p,q,hp,hq,rfl⟩
  obtain ⟨a,ha⟩ := h p hp
  obtain ⟨b,hb⟩ := h q hq
  obtain ⟨c,hc⟩ := hz
  rw [Zsqrtd.re_add,Zsqrtd.im_add] at hc
  omega
