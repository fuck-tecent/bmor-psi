import Mathlib

namespace Disc56

open Zsqrtd
abbrev R := Zsqrtd (-14)

lemma lower (z : R) (hz : z ≠ 0) (hu : ¬ IsUnit z) : 4 ≤ z.norm := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def] at hu
  rw [Zsqrtd.norm_def]
  by_cases hy : z.im = 0
  · have hx : z.re ≠ 0 := fun h => hz (Zsqrtd.ext h hy)
    simp only [hy, mul_zero, sub_zero] at hu ⊢
    have h : z.re ≤ -2 ∨ 2 ≤ z.re := by
      by_contra hf
      have ho : z.re = 1 ∨ z.re = -1 := by omega
      rcases ho with h | h <;> simp [h] at hu
    rcases h with h | h <;> nlinarith
  · have h : 1 ≤ z.im * z.im := by
      rcases show z.im ≤ -1 ∨ 1 ≤ z.im by omega with h | h <;> nlinarith
    nlinarith [sq_nonneg z.re]

lemma irr (z : R) (hl : 1 < z.norm) (hh : z.norm < 20) (hne : z.norm ≠ 16) :
    Irreducible z := by
  refine ⟨by rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]; omega, ?_⟩
  intro x y he
  rw [he, Zsqrtd.norm_mul] at hl hh hne
  by_contra! h
  have hx := lower x (by intro e; simp [e] at hl) h.1
  have hy := lower y (by intro e; simp [e] at hl) h.2
  have hx' : x.norm ≤ 4 := by
    by_contra! hg
    nlinarith [mul_le_mul_of_nonneg_right (show 5 ≤ x.norm by omega) (show 0 ≤ y.norm by omega)]
  have hy' : y.norm ≤ 4 := by
    by_contra! hg
    nlinarith [mul_le_mul_of_nonneg_left (show 5 ≤ y.norm by omega) (show 0 ≤ x.norm by omega)]
  exact hne (by rw [show x.norm = 4 by omega, show y.norm = 4 by omega]; decide)

lemma exclude {p : R} (hp : Prime p) (w u v s t : R)
    (hw : Irreducible w) (hu : ¬ w.norm ∣ u.norm) (hv : ¬ w.norm ∣ v.norm)
    (he : u * v = w * s) (ht : p * u = w * t) : False := by
  have hn := lower p hp.ne_zero hp.not_isUnit
  rcases hp.dvd_or_dvd (show p ∣ w * t from ⟨u, ht.symm⟩) with h | h
  · have heq : w.norm = p.norm := by
      obtain ⟨c,hc⟩ := h
      have hc' := (hw.isUnit_or_isUnit hc).resolve_left hp.not_isUnit
      rw [hc, Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide : (-14:ℤ) ≤ 0) c).mpr hc', mul_one]
    rw [heq] at hu hv
    rcases hp.dvd_or_dvd (show p ∣ u * v by rw [he]; exact dvd_mul_of_dvd_left h _) with ⟨c,hc⟩ | ⟨c,hc⟩
    · exact hu ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
    · exact hv ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  · obtain ⟨c,rfl⟩ := h
    have e := congrArg Zsqrtd.norm ht
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul, mul_left_comm w.norm] at e
    exact hu ⟨c.norm, mul_left_cancel₀ (show p.norm ≠ 0 by omega) e⟩

lemma parity (p : R) (hp : Prime p) : Odd p.re := by
  have hx : ¬ 2 ∣ p.re := by
    rintro ⟨k,hk⟩
    apply exclude hp ⟨2,0⟩ ⟨0,1⟩ ⟨0,-1⟩ ⟨7,0⟩ ⟨-7*p.im,k⟩
      (irr _ (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hk] <;> ring
  rw [Int.odd_iff]
  omega

lemma cross (p : R) (hp : Prime p) : (3:ℤ) ∣ p.re ∨ (3:ℤ) ∣ p.im := by
  have hs : ¬ 3 ∣ p.re + p.im := by
    rintro ⟨k,hk⟩
    apply exclude hp ⟨3,0⟩ ⟨1,1⟩ ⟨1,-1⟩ ⟨5,0⟩ ⟨k-5*p.im,k⟩
      (irr _ (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith
  have hd : ¬ 3 ∣ p.re - p.im := by
    rintro ⟨k,hk⟩
    apply exclude hp ⟨3,0⟩ ⟨1,-1⟩ ⟨1,1⟩ ⟨5,0⟩ ⟨k+5*p.im,-k⟩
      (irr _ (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith
  have hx : p.re % 3 = 0 ∨ p.re % 3 = 1 ∨ p.re % 3 = 2 := by omega
  have hy : p.im % 3 = 0 ∨ p.im % 3 = 1 ∨ p.im % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> omega

end Disc56

theorem Conjectures.Goldbach.AgfImagZnegFourteenCyclicFourStratification : (by
  classical
  exact (∀ π : Zsqrtd (-14), Prime π → Odd π.re) ∧
    (∀ π : Zsqrtd (-14), Prime π → 0 < π.re → 0 < π.im →
      (3 : ℤ) ∣ π.re ∨ (3 : ℤ) ∣ π.im) ∧
    (Irreducible (⟨1, 1⟩ : Zsqrtd (-14)) ∧ ¬ Prime (⟨1, 1⟩ : Zsqrtd (-14))) ∧
    (Irreducible (⟨2, 1⟩ : Zsqrtd (-14)) ∧ ¬ Prime (⟨2, 1⟩ : Zsqrtd (-14)))) := by
  refine ⟨Disc56.parity, fun p hp _ _ => Disc56.cross p hp,
    ⟨Disc56.irr _ (by decide) (by decide) (by decide), ?_⟩,
    Disc56.irr _ (by decide) (by decide) (by decide), ?_⟩
  · intro hp
    exact absurd (Disc56.cross _ hp) (by decide)
  · intro hp
    exact absurd (Disc56.cross _ hp) (by decide)
