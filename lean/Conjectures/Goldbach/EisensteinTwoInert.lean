import Mathlib

theorem Conjectures.Goldbach.EisensteinTwoInert : (by
    classical
    exact Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1) ∧
      QuadraticAlgebra.norm (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1) = 4) := by
  have norm_two : QuadraticAlgebra.norm (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1) = 4 := by decide
  constructor
  · simp only [Prime]
    refine ⟨by decide, ?_, ?_⟩
    · intro hu
      obtain ⟨v, hv⟩ := hu
      have hv4 : QuadraticAlgebra.norm ((v : QuadraticAlgebra ℤ (-1) 1)) = 4 := by
        rw [hv]
        exact norm_two
      have hunit : IsUnit (QuadraticAlgebra.norm ((v : QuadraticAlgebra ℤ (-1) 1))) :=
        ⟨Units.map QuadraticAlgebra.norm v, rfl⟩
      rw [hv4, Int.isUnit_iff_abs_eq] at hunit
      norm_num at hunit
    · intro x y hxy
      have hpar : ∀ r i : ℤ, (2 : ℤ) ∣ r * r + r * i + i * i → (2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ i := by
        intro r i h
        have hkey : ∀ X Y : ZMod 2, X * X + X * Y + Y * Y = 0 → X = 0 ∧ Y = 0 := by decide
        have hz : ((r * r + r * i + i * i : ℤ) : ZMod 2) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact h
        have hc : (r : ZMod 2) * (r : ZMod 2) + (r : ZMod 2) * (i : ZMod 2)
            + (i : ZMod 2) * (i : ZMod 2) = 0 := by
          rw [← hz]
          push_cast
          ring
        obtain ⟨hr, hi⟩ := hkey (r : ZMod 2) (i : ZMod 2) hc
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp hr,
          (ZMod.intCast_zmod_eq_zero_iff_dvd i 2).mp hi⟩
      have hdvd : ∀ z : QuadraticAlgebra ℤ (-1) 1,
          (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1) ∣ z ↔ (2 : ℤ) ∣ QuadraticAlgebra.norm z := by
        intro z
        constructor
        · rintro ⟨w, hw⟩
          refine ⟨2 * QuadraticAlgebra.norm w, ?_⟩
          calc QuadraticAlgebra.norm z
              = QuadraticAlgebra.norm ((⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1) * w) := by rw [hw]
            _ = QuadraticAlgebra.norm (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1)
                  * QuadraticAlgebra.norm w := map_mul _ _ _
            _ = 2 * (2 * QuadraticAlgebra.norm w) := by rw [norm_two]; ring
        · intro hz
          have hz' : (2 : ℤ) ∣ z.re * z.re + z.re * z.im + z.im * z.im := by
            simpa [QuadraticAlgebra.norm_def] using hz
          obtain ⟨hr, hi⟩ := hpar z.re z.im hz'
          obtain ⟨k, hk⟩ := hr
          obtain ⟨l, hl⟩ := hi
          refine ⟨⟨k, l⟩, ?_⟩
          have hre : (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1).re = 2 := rfl
          have him : (⟨2, 0⟩ : QuadraticAlgebra ℤ (-1) 1).im = 0 := rfl
          ext
          · simp only [QuadraticAlgebra.re_mul, hre, him]
            rw [← hk]
            ring
          · simp only [QuadraticAlgebra.im_mul, hre, him]
            rw [← hl]
            ring
      have hn : (2 : ℤ) ∣ QuadraticAlgebra.norm (x * y) := (hdvd (x * y)).mp hxy
      rw [map_mul] at hn
      rcases Int.prime_two.dvd_mul.mp hn with hx | hy
      · exact Or.inl ((hdvd x).mpr hx)
      · exact Or.inr ((hdvd y).mpr hy)
  · exact norm_two
