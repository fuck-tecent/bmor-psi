import Mathlib

namespace Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwoAux

theorem dvd_iff (z : Zsqrtd (-2)) : (⟨0, 1⟩ : Zsqrtd (-2)) ∣ z ↔ (2 : ℤ) ∣ z.re := by
  constructor
  · rintro ⟨w, rfl⟩
    have h : ((⟨0, 1⟩ : Zsqrtd (-2)) * w).re = 0 * w.re + (-2) * 1 * w.im := rfl
    rw [h]
    exact ⟨-w.im, by ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im, -k⟩, ?_⟩
    apply Zsqrtd.ext
    · have h : ((⟨0, 1⟩ : Zsqrtd (-2)) * ⟨z.im, -k⟩).re = 0 * z.im + (-2) * 1 * (-k) := rfl
      rw [h, hk]
      ring
    · have h : ((⟨0, 1⟩ : Zsqrtd (-2)) * ⟨z.im, -k⟩).im = 0 * (-k) + 1 * z.im := rfl
      rw [h]
      ring

theorem prime_s : Prime (⟨0, 1⟩ : Zsqrtd (-2)) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)]
    decide
  · intro a b hab
    rw [dvd_iff] at hab
    rw [dvd_iff, dvd_iff]
    have h : (a * b).re = a.re * b.re + (-2) * a.im * b.im := rfl
    rw [h] at hab
    obtain ⟨k, hk⟩ := hab
    have h2 : (2 : ℤ) ∣ a.re * b.re := ⟨k + a.im * b.im, by linarith⟩
    exact Int.prime_two.dvd_or_dvd h2

theorem nosq2 (a : ℤ) : a * a ≠ 2 := by
  intro h
  have hu : a ≤ 1 := by
    by_contra hc
    have h2 : 2 ≤ a := by omega
    nlinarith
  have hl : -1 ≤ a := by
    by_contra hc
    have h2 : a ≤ -2 := by omega
    nlinarith
  have h3 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases h3 with h3 | h3 | h3 <;> rw [h3] at h <;> norm_num at h

theorem norm2 (z : Zsqrtd (-2)) : z.norm = 2 ↔ (z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩) := by
  constructor
  · intro h
    rw [Zsqrtd.norm_def] at h
    have h' : z.re * z.re + 2 * (z.im * z.im) = 2 := by linarith
    have hb1 : z.im ≤ 1 := by
      by_contra hc
      have h2 : 2 ≤ z.im := by omega
      nlinarith [mul_self_nonneg z.re]
    have hb2 : -1 ≤ z.im := by
      by_contra hc
      have h2 : z.im ≤ -2 := by omega
      nlinarith [mul_self_nonneg z.re]
    have hb : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
    rcases hb with hb | hb | hb
    · rw [hb] at h'
      have ha : z.re = 0 := mul_self_eq_zero.mp (by linarith)
      right
      exact Zsqrtd.ext ha hb
    · rw [hb] at h'
      exfalso
      exact nosq2 z.re (by linarith)
    · rw [hb] at h'
      have ha : z.re = 0 := mul_self_eq_zero.mp (by linarith)
      left
      exact Zsqrtd.ext ha hb
  · rintro (rfl | rfl)
    · decide
    · decide

end Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwoAux

theorem Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwo : (by
  classical
  exact ((⟨2, 0⟩ : Zsqrtd (-2)) = -((⟨0, 1⟩ : Zsqrtd (-2)) ^ 2)) ∧
    Prime (⟨0, 1⟩ : Zsqrtd (-2)) ∧
    (∀ z : Zsqrtd (-2), z.norm = 2 ↔ (z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩))) := by
  refine ⟨?_, Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwoAux.prime_s, Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwoAux.norm2⟩
  first
    | decide
    | (rw [pow_two]; decide)
