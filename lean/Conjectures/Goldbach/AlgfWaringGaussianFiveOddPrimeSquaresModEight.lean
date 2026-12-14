import Mathlib

theorem Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresModEight : (by
  classical
  exact ∀ p₁ p₂ p₃ p₄ p₅ : GaussianInt,
    Prime p₁ → Prime p₂ → Prime p₃ → Prime p₄ → Prime p₅ →
    Odd (p₁.re + p₁.im) → Odd (p₂.re + p₂.im) → Odd (p₃.re + p₃.im) →
    Odd (p₄.re + p₄.im) → Odd (p₅.re + p₅.im) →
    let z : GaussianInt := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2
    Odd z.re ∧ (4 : ℤ) ∣ z.im) := by
  classical
  intro p₁ p₂ p₃ p₄ p₅ hq1 hq2 hq3 hq4 hq5 h1 h2 h3 h4 h5
  show Odd (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2).re ∧
    (4 : ℤ) ∣ (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2).im
  have hre : ∀ x : GaussianInt, (x ^ 2).re = x.re ^ 2 - x.im ^ 2 := by
    intro x
    rw [pow_two, Zsqrtd.re_mul]
    ring
  have him : ∀ x : GaussianInt, (x ^ 2).im = 2 * (x.re * x.im) := by
    intro x
    rw [pow_two, Zsqrtd.im_mul]
    ring
  have hoddre : ∀ x : GaussianInt, Odd (x.re + x.im) → Odd (x ^ 2).re := by
    intro x hx
    rw [hre]
    have h1 : x.re ^ 2 - x.im ^ 2 = (x.re - x.im) * (x.re + x.im) := by ring
    rw [h1]
    have h2 : Odd (x.re - x.im) := by
      have e : x.re - x.im = (x.re + x.im) - 2 * x.im := by ring
      rw [e]
      exact hx.sub_even ⟨x.im, by ring⟩
    exact h2.mul hx
  have hfourim : ∀ x : GaussianInt, Odd (x.re + x.im) → (4 : ℤ) ∣ (x ^ 2).im := by
    intro x hx
    rw [him]
    have hev : Even (x.re * x.im) := by
      rcases Int.even_or_odd x.re with ha | ha
      · obtain ⟨k, hk⟩ := ha
        exact ⟨k * x.im, by rw [hk]; ring⟩
      · have hb : Even x.im := by
          have e : x.im = (x.re + x.im) - x.re := by ring
          rw [e]
          exact hx.sub_odd ha
        obtain ⟨k, hk⟩ := hb
        exact ⟨x.re * k, by rw [hk]; ring⟩
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by rw [hk]; ring⟩
  constructor
  · have e : (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2).re
        = (p₁ ^ 2).re + (p₂ ^ 2).re + (p₃ ^ 2).re + (p₄ ^ 2).re + (p₅ ^ 2).re := by
      simp only [Zsqrtd.re_add]
    rw [e]
    obtain ⟨k1, hk1⟩ := hoddre p₁ h1
    obtain ⟨k2, hk2⟩ := hoddre p₂ h2
    obtain ⟨k3, hk3⟩ := hoddre p₃ h3
    obtain ⟨k4, hk4⟩ := hoddre p₄ h4
    obtain ⟨k5, hk5⟩ := hoddre p₅ h5
    exact ⟨k1 + k2 + k3 + k4 + k5 + 2, by rw [hk1, hk2, hk3, hk4, hk5]; ring⟩
  · have e : (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2).im
        = (p₁ ^ 2).im + (p₂ ^ 2).im + (p₃ ^ 2).im + (p₄ ^ 2).im + (p₅ ^ 2).im := by
      simp only [Zsqrtd.im_add]
    rw [e]
    obtain ⟨a1, ha1⟩ := hfourim p₁ h1
    obtain ⟨a2, ha2⟩ := hfourim p₂ h2
    obtain ⟨a3, ha3⟩ := hfourim p₃ h3
    obtain ⟨a4, ha4⟩ := hfourim p₄ h4
    obtain ⟨a5, ha5⟩ := hfourim p₅ h5
    exact ⟨a1 + a2 + a3 + a4 + a5, by rw [ha1, ha2, ha3, ha4, ha5]; ring⟩
