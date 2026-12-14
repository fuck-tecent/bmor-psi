import Mathlib

theorem Conjectures.Goldbach.AgfWaringGaussianTwoOctantSquaresModEightObstruction : (by
  classical
  exact ∀ z : GaussianInt,
    (z.re + z.im) % 8 = 4 →
    ¬ ∃ q₁ q₂ : GaussianInt,
      0 < q₁.im ∧ q₁.im < q₁.re ∧ Odd (q₁.re + q₁.im) ∧ Prime q₁ ∧
      0 < q₂.im ∧ q₂.im < q₂.re ∧ Odd (q₂.re + q₂.im) ∧ Prime q₂ ∧
      q₁ ^ 2 + q₂ ^ 2 = z) := by
  intro z hz
  rintro ⟨x,y,_,_,hx,_,_,_,hy,_,rfl⟩
  have aux (q : GaussianInt) (hs : Odd (q.re+q.im)) :
      ((q^2).re + (q^2).im) % 8 = 1 ∨ ((q^2).re + (q^2).im) % 8 = 7 := by
    have hre : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by
      rw [pow_two, Zsqrtd.re_mul]
      ring
    have him : (q ^ 2).im = 2*q.re*q.im := by
      rw [pow_two, Zsqrtd.im_mul]
      ring
    rw [hre, him]
    have hodd : (q.re+q.im)^2 % 8 = 1 := by
      obtain ⟨k,hk⟩ := hs
      rw [hk]
      obtain ⟨u,hu|hu⟩ := Int.even_or_odd' k <;> rw [hu] <;> ring_nf <;> omega
    have he : (2*q.im^2) % 8 = 0 ∨ (2*q.im^2) % 8 = 2 := by
      obtain ⟨u,hu|hu⟩ := Int.even_or_odd' q.im <;> rw [hu] <;> ring_nf <;> omega
    rw [show q.re^2 - q.im^2 + 2*q.re*q.im = (q.re+q.im)^2 - 2*q.im^2 by ring]
    omega
  have h1 := aux x hx
  have h2 := aux y hy
  rw [Zsqrtd.re_add, Zsqrtd.im_add] at hz
  omega
