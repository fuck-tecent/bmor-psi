import Mathlib

namespace Conjectures.Goldbach.AgfImagZnegTwentyoneKleinFourDavenportThree_aux

open Zsqrtd

private abbrev R := Zsqrtd (-21)

private theorem bound (x : R) (hp : 0 < x.norm) (hu : ¬ IsUnit x) :
    x.norm = 4 ∨ 9 ≤ x.norm := by
  have h1 : x.norm ≠ 1 := mt (norm_eq_one_iff' (by decide) x).mp hu
  by_cases hi : x.im = 0
  · simp only [norm_def, hi, mul_zero, sub_zero] at hp h1 ⊢
    by_cases h : -2 ≤ x.re ∧ x.re ≤ 2
    · obtain ⟨hl, hr⟩ := h
      generalize x.re = t at *
      interval_cases t <;> norm_num at *
    · right
      rcases le_or_gt x.re (-3) with ht | ht
      · nlinarith
      · have : 3 ≤ x.re := by omega
        nlinarith
  · right
    rw [norm_def]
    have hh : 1 ≤ x.im * x.im := by
      have := mul_self_pos.mpr hi
      omega
    nlinarith [sq_nonneg x.re]

private theorem irr (z : R) (hz : z.norm = 25 ∨ z.norm = 30) : Irreducible z := by
  constructor
  · rw [← norm_eq_one_iff' (by decide)]
    omega
  intro x y h
  rw [h, norm_mul] at hz
  by_contra! hn
  have hx := norm_nonneg (by decide : (-21 : ℤ) ≤ 0) x
  have hy := norm_nonneg (by decide : (-21 : ℤ) ≤ 0) y
  have hx' : 0 < x.norm := by
    by_contra! he
    rw [le_antisymm he hx, zero_mul] at hz
    omega
  have hy' : 0 < y.norm := by
    by_contra! he
    rw [le_antisymm he hy, mul_zero] at hz
    omega
  have h30 : x.norm * y.norm ≤ 30 := by omega
  rcases bound x hx' hn.1 with h1 | h1 <;> rcases bound y hy' hn.2 with h2 | h2
  · rw [h1, h2] at hz
    omega
  · nlinarith
  · nlinarith
  · nlinarith

private theorem parity (p : R) (hp : Prime p) : Odd (p.re + p.im) := by
  let u : R := ⟨1, 1⟩
  have hn : 0 < p.norm := lt_of_le_of_ne (norm_nonneg (by decide) p)
    (Ne.symm (mt (norm_eq_zero_iff (by decide) p).mp hp.ne_zero))
  have h2 : ¬ p ∣ 2 := by
    intro h
    have hd : p ∣ u := hp.dvd_of_dvd_pow (n := 2)
      (h.trans (show (2 : R) ∣ u ^ 2 from ⟨⟨-10, 1⟩, by decide⟩))
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := hd
    have h4 : (4 : ℤ) = p.norm * x.norm := by
      rw [← norm_mul, ← hx]
      decide
    have h22 : (22 : ℤ) = p.norm * y.norm := by
      rw [← norm_mul, ← hy]
      decide
    have ht : p.norm ∣ 2 := by
      refine ⟨y.norm - 5 * x.norm, ?_⟩
      linear_combination h22 - 5 * h4
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
    rcases bound p hn hp.not_isUnit with h | h <;> omega
  by_contra ho
  obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp ho
  let x : R := ⟨k - 11 * p.im, k⟩
  have he : p * u = 2 * x := by
    ext <;> simp [x, u, two_mul] <;> omega
  have hd : p ∣ 2 * x := ⟨u, he.symm⟩
  obtain ⟨y,hy⟩ := (hp.dvd_or_dvd hd).resolve_left h2
  have hzero : p * (u - 2 * y) = 0 := by
    rw [mul_sub, he, hy]
    ring
  have hz := congrArg Zsqrtd.norm hzero
  rw [norm_mul, norm_zero] at hz
  have heq := sub_eq_zero.mp ((norm_eq_zero_iff (by decide) _).mp
    ((mul_eq_zero.mp hz).resolve_left hn.ne'))
  have hr := congrArg Zsqrtd.re heq
  simp [u, two_mul] at hr
  omega

end Conjectures.Goldbach.AgfImagZnegTwentyoneKleinFourDavenportThree_aux

open Conjectures.Goldbach.AgfImagZnegTwentyoneKleinFourDavenportThree_aux

theorem Conjectures.Goldbach.AgfImagZnegTwentyoneKleinFourDavenportThree : (by
  classical
  exact (∀ π : Zsqrtd (-21), Prime π → Odd (π.re + π.im)) ∧
    (Irreducible (⟨3, 1⟩ : Zsqrtd (-21)) ∧ ¬ Prime (⟨3, 1⟩ : Zsqrtd (-21))) ∧
    (Irreducible (⟨2, 1⟩ : Zsqrtd (-21)) ∧ ¬ Prime (⟨2, 1⟩ : Zsqrtd (-21))) ∧
    ((⟨3, 1⟩ : Zsqrtd (-21)) * ⟨3, -1⟩ = 2 * 3 * 5)) := by
  refine ⟨parity, ⟨irr _ (by decide), ?_⟩, ⟨irr _ (by decide), ?_⟩, by decide⟩
  · intro h
    have hh := parity _ h
    norm_num [Odd] at hh
  · intro h
    have hd : (⟨2, 1⟩ : Zsqrtd (-21)) ∣ 5 ^ 2 := ⟨⟨2, -1⟩, by decide⟩
    obtain ⟨y,hy⟩ := h.dvd_of_dvd_pow hd
    have hr := congrArg Zsqrtd.re hy
    have hi := congrArg Zsqrtd.im hy
    norm_num at hr hi
    omega
