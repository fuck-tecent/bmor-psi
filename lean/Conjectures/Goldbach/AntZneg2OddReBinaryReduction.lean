import Mathlib

theorem Conjectures.Goldbach.AntZneg2OddReBinaryReduction : (by
  classical
  exact ∀ z : Zsqrtd (-2),
    z.re % 2 ≠ 0 →
    ((∃ p q : Zsqrtd (-2), Prime p ∧ Prime q ∧ p + q = z) ↔
      (Prime (z - ⟨0, 1⟩) ∨ Prime (z + ⟨0, 1⟩)))) := by
  intro z hz
  have key_dvd : ∀ w : Zsqrtd (-2), (⟨0, 1⟩ : Zsqrtd (-2)) ∣ w ↔ (2 : ℤ) ∣ w.re := by
    intro w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨-c.im, by simp [Zsqrtd.re_mul]⟩
    · rintro ⟨m, hm⟩
      refine ⟨⟨w.im, -m⟩, ?_⟩
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, hm]
  have hs : (⟨0, 1⟩ : Zsqrtd (-2)).norm = 2 := by
    norm_num [Zsqrtd.norm_def]
  have normc : ∀ c : Zsqrtd (-2), c.norm = c.re * c.re + 2 * (c.im * c.im) := by
    intro c
    rw [Zsqrtd.norm_def]
    ring
  have norm_nonneg' : ∀ c : Zsqrtd (-2), 0 ≤ c.norm := by
    intro c
    rw [normc]
    nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]
  have im_zero : ∀ c : Zsqrtd (-2), c.norm ≤ 1 → c.im = 0 := by
    intro c h1
    rw [normc] at h1
    have : c.im * c.im ≤ 0 := by nlinarith [mul_self_nonneg c.re]
    exact mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))
  have norm_one : ∀ c : Zsqrtd (-2), c.norm = 1 → c = 1 ∨ c = -1 := by
    intro c h1
    have him := im_zero c h1.le
    rw [normc, him] at h1
    have hre : c.re * c.re = 1 := by linarith
    rcases mul_self_eq_one_iff.1 hre with h | h
    · left
      ext <;> simp [h, him]
    · right
      ext <;> simp [h, him]
  have norm_zero' : ∀ c : Zsqrtd (-2), c.norm = 0 → c = 0 := by
    intro c h0
    have him := im_zero c (by rw [h0]; norm_num)
    rw [normc, him] at h0
    have hre : c.re = 0 := mul_self_eq_zero.1 (by linarith)
    ext <;> simp [him, hre]
  have s_prime : Prime (⟨0, 1⟩ : Zsqrtd (-2)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Zsqrtd.im h
      simp at this
    · intro h
      have h1 := (Zsqrtd.isUnit_iff_norm_isUnit _).1 h
      rw [hs, Int.isUnit_iff] at h1
      norm_num at h1
    · intro a b hab
      rw [key_dvd] at hab
      rw [key_dvd, key_dvd]
      simp only [Zsqrtd.re_mul] at hab
      have h2 : (2 : ℤ) ∣ a.re * b.re := by
        have h3 : (2 : ℤ) ∣ (-2) * a.im * b.im := ⟨-(a.im * b.im), by ring⟩
        exact (dvd_add_left h3).1 hab
      exact Int.prime_two.dvd_or_dvd h2
  have even_prime : ∀ p : Zsqrtd (-2), Prime p → (2 : ℤ) ∣ p.re →
      p = ⟨0, 1⟩ ∨ p = -⟨0, 1⟩ := by
    intro p hp he
    obtain ⟨c, hc⟩ := (key_dvd p).2 he
    have hN : p.norm = 2 * c.norm := by
      rw [hc, Zsqrtd.norm_mul, hs]
    rcases hp.2.2 _ _ (show p ∣ (⟨0, 1⟩ : Zsqrtd (-2)) * c from ⟨1, by rw [mul_one, hc]⟩) with h | h
    · obtain ⟨e, he'⟩ := h
      have h2 : (2 : ℤ) = p.norm * e.norm := by
        have := congrArg Zsqrtd.norm he'
        rw [Zsqrtd.norm_mul, hs] at this
        exact this
      rw [hN] at h2
      have hce : c.norm * e.norm = 1 := by linarith
      have hc1 : c.norm = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hce with h | h
        · exact h
        · have := norm_nonneg' c
          omega
      rcases norm_one c hc1 with rfl | rfl
      · left
        rw [hc, mul_one]
      · right
        rw [hc, mul_neg_one]
    · obtain ⟨e, he'⟩ := h
      have h3 : c.norm = 2 * c.norm * e.norm := by
        have := congrArg Zsqrtd.norm he'
        rw [Zsqrtd.norm_mul, hN] at this
        exact this
      have h4 : c.norm * (1 - 2 * e.norm) = 0 := by linear_combination h3
      have hc0 : c.norm = 0 := by
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · omega
      have hc' : c = 0 := norm_zero' c hc0
      exact absurd (by rw [hc, hc', mul_zero]) hp.1
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rw [Zsqrtd.re_add] at hz
    by_cases hpe : (2 : ℤ) ∣ p.re
    · rcases even_prime p hp hpe with rfl | rfl
      · left
        convert hq using 1
        ring
      · right
        convert hq using 1
        ring
    · have hqe : (2 : ℤ) ∣ q.re := by omega
      rcases even_prime q hq hqe with rfl | rfl
      · left
        convert hp using 1
        ring
      · right
        convert hp using 1
        ring
  · rintro (h | h)
    · exact ⟨⟨0, 1⟩, z - ⟨0, 1⟩, s_prime, h, by ring⟩
    · exact ⟨-⟨0, 1⟩, z + ⟨0, 1⟩, s_prime.neg, h, by ring⟩
