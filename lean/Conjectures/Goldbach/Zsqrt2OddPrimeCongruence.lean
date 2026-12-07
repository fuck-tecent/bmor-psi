import Mathlib

theorem Conjectures.Goldbach.Zsqrt2OddPrimeCongruence : (by
    classical
    exact ∀ z : Zsqrtd 2, Prime z → ¬ Associated z ⟨0, 1⟩ →
      ∃ w : Zsqrtd 2, z = 1 + ⟨0, 1⟩ * w) := by
  classical
  intro z hz hnotassoc
  rcases Int.even_or_odd z.re with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    have hmul : z = ⟨0, 1⟩ * ⟨z.im, k⟩ := by
      ext <;> simp [hk]
      ring
    have hdvd : z ∣ ⟨0, 1⟩ * ⟨z.im, k⟩ := ⟨1, by rw [mul_one, ← hmul]⟩
    rcases hz.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have h1 : ⟨0, 1⟩ * (⟨z.im, k⟩ * c) = (⟨0, 1⟩ : Zsqrtd 2) := by
        rw [← mul_assoc, ← hmul, ← hc]
      have hre : (⟨0, 1⟩ * (⟨z.im, k⟩ * c) : Zsqrtd 2).re = 0 := by
        rw [h1]
      have him : (⟨0, 1⟩ * (⟨z.im, k⟩ * c) : Zsqrtd 2).im = 1 := by
        rw [h1]
      simp at hre him
      have hone : (⟨z.im, k⟩ : Zsqrtd 2) * c = 1 := by
        ext
        · simpa using him
        · simp
          omega
      have huc : IsUnit c :=
        ⟨⟨c, ⟨z.im, k⟩, by rw [mul_comm]; exact hone, hone⟩, rfl⟩
      rcases huc with ⟨u, hu⟩
      apply hnotassoc
      exact ⟨u, by rw [hu, ← hc]⟩
    · have hnorm_ne : z.norm ≠ 0 := by
        intro h0
        have hsq : z.re ^ 2 = 2 * z.im ^ 2 := by
          have : z.re * z.re - 2 * z.im * z.im = 0 := h0
          linarith
        by_cases him : z.im = 0
        · have hre : z.re = 0 := by nlinarith
          exact hz.ne_zero (Zsqrtd.ext hre him)
        · have him_r : (z.im : ℝ) ≠ 0 := Int.cast_ne_zero.mpr him
          have hsq_r : ((z.re : ℝ) / (z.im : ℝ)) ^ 2 = 2 := by
            rw [div_pow, div_eq_iff (pow_ne_zero 2 him_r)]
            exact_mod_cast hsq
          have hsqrt : Real.sqrt 2 = |((z.re : ℚ) / (z.im : ℚ) : ℝ)| := by
            rw [← hsq_r, Real.sqrt_sq_eq_abs]
            push_cast
            rfl
          have hrat : Irrational (Real.sqrt 2) := irrational_sqrt_two
          rw [hsqrt] at hrat
          have : |((z.re : ℚ) / (z.im : ℚ) : ℝ)| = ((|(z.re : ℚ) / (z.im : ℚ)| : ℚ) : ℝ) := by
            push_cast
            rfl
          rw [this] at hrat
          exact hrat ⟨|(z.re : ℚ) / (z.im : ℚ)|, rfl⟩
      have hzeq : z = z * (⟨0, 1⟩ * c) := by
        calc
          z = ⟨0, 1⟩ * ⟨z.im, k⟩ := hmul
          _ = ⟨0, 1⟩ * (z * c) := by rw [hc]
          _ = z * (⟨0, 1⟩ * c) := by ring
      have hne : z.norm = z.norm * (⟨0, 1⟩ : Zsqrtd 2).norm * c.norm := by
        have h1 := congrArg Zsqrtd.norm hzeq
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, ← mul_assoc] at h1
        exact h1
      have hval : (⟨0, 1⟩ : Zsqrtd 2).norm = -2 := by simp [Zsqrtd.norm]
      rw [hval] at hne
      have h1 : z.norm * (1 + 2 * c.norm) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact hnorm_ne h
      · omega
  · refine ⟨⟨z.im, k⟩, ?_⟩
    ext <;> simp [hk]
    ring
