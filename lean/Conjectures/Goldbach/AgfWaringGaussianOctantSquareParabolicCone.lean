import Mathlib

theorem Conjectures.Goldbach.AgfWaringGaussianOctantSquareParabolicCone : (by
  classical
  exact ∀ q : GaussianInt,
    0 < q.im → q.im < q.re → Odd (q.re + q.im) →
    0 < (q ^ 2).re ∧ 0 < (q ^ 2).im ∧
    2 * (q ^ 2).im ≤ (q ^ 2).re ^ 2 - 1 ∧
    (4 : ℤ) ∣ (q ^ 2).im ∧
    (((q ^ 2).re + (q ^ 2).im) % 8 = 1 ∨ ((q ^ 2).re + (q ^ 2).im) % 8 = 7)) := by
  intro q hy hxy hs
  have hre : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by
    rw [pow_two, Zsqrtd.re_mul]
    ring
  have him : (q ^ 2).im = 2*q.re*q.im := by
    rw [pow_two, Zsqrtd.im_mul]
    ring
  rw [hre, him]
  have hx : 0 < q.re := by omega
  have hd : 1 ≤ q.re - q.im := by omega
  have h1 : 0 ≤ (q.re-q.im)^2-1 := by nlinarith
  have h2 : 0 ≤ (q.re+q.im)^2+1 := by positivity
  refine ⟨by nlinarith, by positivity, ?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg h1 h2]
  · obtain ⟨k,hk⟩ := hs
    obtain ⟨u,hu|hu⟩ := Int.even_or_odd' q.re
    · rw [hu]
      exact ⟨u*q.im, by ring⟩
    · have hv : q.im = 2*(k-u) := by omega
      rw [hv]
      exact ⟨q.re*(k-u), by ring⟩
  · have hodd : (q.re+q.im)^2 % 8 = 1 := by
      obtain ⟨k,hk⟩ := hs
      rw [hk]
      obtain ⟨u,hu|hu⟩ := Int.even_or_odd' k <;> rw [hu] <;> ring_nf <;> omega
    have he : (2*q.im^2) % 8 = 0 ∨ (2*q.im^2) % 8 = 2 := by
      obtain ⟨u,hu|hu⟩ := Int.even_or_odd' q.im <;> rw [hu] <;> ring_nf <;> omega
    rw [show q.re^2 - q.im^2 + 2*q.re*q.im = (q.re+q.im)^2 - 2*q.im^2 by ring]
    omega
