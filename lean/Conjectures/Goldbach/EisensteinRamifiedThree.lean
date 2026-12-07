import Mathlib

theorem Conjectures.Goldbach.EisensteinRamifiedThree : (by
    classical
    exact Prime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 1) ∧
      QuadraticAlgebra.norm (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 1) = 3 ∧
      ((3 : QuadraticAlgebra ℤ (-1) 1) =
        (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 1) ^ 2 * ⟨1, -1⟩)) := by
  have hnorm : QuadraticAlgebra.norm (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 1) = 3 := by
    norm_num [QuadraticAlgebra.norm_def]
  -- Here omega ^ 2 = omega - 1, so (1 + omega) * (c + d omega) = (c - d) + (c + 2 d) omega.
  -- Hence 1 + omega divides x exactly when 3 divides x.re - x.im.
  have hdvd : ∀ x : QuadraticAlgebra ℤ (-1) 1,
      (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 1) ∣ x ↔ (3 : ℤ) ∣ x.re - x.im := by
    intro x
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨-c.im, ?_⟩
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      ring
    · rintro ⟨e, he⟩
      refine ⟨⟨x.re - e, -e⟩, ?_⟩
      ext
      · simp only [QuadraticAlgebra.re_mul]
        ring
      · simp only [QuadraticAlgebra.im_mul]
        linarith
  refine ⟨⟨?_, ?_, ?_⟩, hnorm, ?_⟩
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    simp at h1
  · intro hu
    have h1 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
    rw [hnorm, Int.isUnit_iff] at h1
    omega
  · intro x y h
    rw [hdvd] at h
    rw [hdvd, hdvd]
    have h2 : (x * y).re - (x * y).im =
        (x.re - x.im) * (y.re - y.im) - 3 * (x.im * y.im) := by
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      ring
    rw [h2] at h
    have h3 : (3 : ℤ) ∣ 3 * (x.im * y.im) := ⟨x.im * y.im, rfl⟩
    exact Int.prime_three.dvd_or_dvd ((dvd_sub_left h3).mp h)
  · ext <;> norm_num [pow_two, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
