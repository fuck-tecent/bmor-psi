import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntWaringZneg2OddSquareAndFourthPower : (by
  classical
  exact ∀ z : Zsqrtd (-2),
    z.norm % 2 ≠ 0 →
    ((⟨2, 0⟩ : Zsqrtd (-2)) ∣ (z ^ 2 - 1)) ∧
    (z ^ 4 - 1).re % 8 = 0 ∧ (z ^ 4 - 1).im % 4 = 0) := by
  classical
  intro z hodd
  have hn : z.norm = z.re * z.re + 2 * (z.im * z.im) := by
    simp [Zsqrtd.norm_def]; ring
  rw [hn] at hodd
  have hre_odd : z.re % 2 = 1 := by
    have h1 : (z.re * z.re) % 2 = ((z.re % 2) * (z.re % 2)) % 2 := Int.mul_emod z.re z.re 2
    have hr : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
    rcases hr with hr | hr
    · exfalso; rw [hr] at h1; omega
    · exact hr
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z.re = 2 * k + 1 := ⟨z.re / 2, by omega⟩
  have hsq_re : (z ^ 2 - 1).re = z.re ^ 2 - 2 * z.im ^ 2 - 1 := by
    simp [sq, Zsqrtd.re_mul]; ring
  have hsq_im : (z ^ 2 - 1).im = 2 * z.re * z.im := by
    simp [sq, Zsqrtd.im_mul]; ring
  have h4_re : (z ^ 4 - 1).re = z.re ^ 4 - 12 * z.re ^ 2 * z.im ^ 2 + 4 * z.im ^ 4 - 1 := by
    have h4 : z ^ 4 = (z * z) * (z * z) := by ring
    rw [h4]
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  have h4_im : (z ^ 4 - 1).im = 4 * (z.re * z.im * (z.re ^ 2 - 2 * z.im ^ 2)) := by
    have h4 : z ^ 4 = (z * z) * (z * z) := by ring
    rw [h4]
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨2 * k * (k + 1) - z.im ^ 2, z.re * z.im⟩, ?_⟩
    ext
    · rw [hsq_re, Zsqrtd.re_mul, hk]; ring
    · rw [hsq_im, Zsqrtd.im_mul]; ring
  · rw [h4_re, hk]
    have hfactor : (2 * k + 1) ^ 4 - 12 * (2 * k + 1) ^ 2 * z.im ^ 2 + 4 * z.im ^ 4 - 1 =
        8 * (2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k - 6 * (k ^ 2 + k) * z.im ^ 2) +
        4 * z.im ^ 2 * (z.im ^ 2 - 3) := by ring
    rw [hfactor]
    have hb : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
    rcases hb with hb | hb
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, z.im = 2 * m := ⟨z.im / 2, by omega⟩
      rw [hm]
      have : 4 * (2 * m) ^ 2 * ((2 * m) ^ 2 - 3) = 8 * (2 * m ^ 2 * (4 * m ^ 2 - 3)) := by ring
      rw [this]; omega
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, z.im = 2 * m + 1 := ⟨z.im / 2, by omega⟩
      rw [hm]
      have : 4 * (2 * m + 1) ^ 2 * ((2 * m + 1) ^ 2 - 3) =
          8 * ((2 * m + 1) ^ 2 * (2 * m ^ 2 + 2 * m - 1)) := by ring
      rw [this]; omega
  · rw [h4_im]; omega
