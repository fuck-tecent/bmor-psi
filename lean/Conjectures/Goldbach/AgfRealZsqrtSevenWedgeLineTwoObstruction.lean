import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private lemma seven_line (p : Zsqrtd 7) (hp : Prime p)
    (hr : 0 < p.re) (hn : 0 < p.norm) (hi : p.im = 1) :
    (3 : ℤ) ∣ p.re := by
  by_contra h
  have hnorm : p.norm = p.re * p.re - 7 := by simp [Zsqrtd.norm_def, hi]
  have h4 : 4 ≤ p.re := by
    by_contra! hlt
    have hle : p.re ≤ 2 := by omega
    nlinarith
  have hbig : 9 ≤ p.norm := by nlinarith
  obtain ⟨s, t, hs, ht⟩ : ∃ s t : ℤ, s * s = 4 ∧ p.re = s + 3 * t := by
    rcases (show (3 : ℤ) ∣ p.re - 2 ∨ (3 : ℤ) ∣ p.re + 2 by omega) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨2, t, by norm_num, by omega⟩
    · exact ⟨-2, t, by norm_num, by omega⟩
  let u : Zsqrtd 7 := ⟨s, 1⟩
  let v : Zsqrtd 7 := ⟨1 - s * t, t⟩
  have hu : u.norm = -3 := by simp [Zsqrtd.norm_def, u, hs]
  have he : p = u * v := by
    apply Zsqrtd.ext
    · change p.re = s * (1 - s * t) + 7 * 1 * t
      rw [ht]
      linear_combination t * hs
    · change p.im = s * t + 1 * (1 - s * t)
      rw [hi]
      ring
  rcases hp.dvd_or_dvd (show p ∣ u * v from he ▸ dvd_refl p) with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [hw, Zsqrtd.norm_mul] at hu
    rcases (show w.norm ≤ -1 ∨ 0 ≤ w.norm by omega) with hw' | hw' <;> nlinarith
  · have he' := congrArg Zsqrtd.norm he
    rw [hw, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hu] at he'
    have : 1 = -3 * w.norm := mul_left_cancel₀ hn.ne' (by linarith)
    omega

theorem Conjectures.Goldbach.AgfRealZsqrtSevenWedgeLineTwoObstruction : (by
  classical
  exact ∀ a : ℤ, ¬ ((3 : ℤ) ∣ a) →
    ¬ ∃ p q : Zsqrtd 7,
      Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < p.norm ∧
      0 < q.re ∧ 0 < q.im ∧ 0 < q.norm ∧
      p + q = ⟨a, 2⟩) := by
  rintro a ha ⟨p, q, hp, hq, hpr, hpi, hpn, hqr, hqi, hqn, he⟩
  have hr : p.re + q.re = a := congrArg Zsqrtd.re he
  have hi : p.im + q.im = 2 := congrArg Zsqrtd.im he
  apply ha
  rw [← hr]
  exact dvd_add (seven_line p hp hpr hpn (by omega)) (seven_line q hq hqr hqn (by omega))
