import Mathlib

theorem Conjectures.Goldbach.AntQgold5RamifiedFiveTotallyPositiveGen : (by
  classical
  exact ((⟨5, 0⟩ : QuadraticAlgebra ℤ 1 1) = (⟨-1, 2⟩ : QuadraticAlgebra ℤ 1 1) ^ 2) ∧
    Prime (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1) ∧
    QuadraticAlgebra.norm (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1) = 5 ∧
    0 < 2 * (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1).re + (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1).im) := by
  let p : QuadraticAlgebra ℤ 1 1 := ⟨2, 1⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let res (z : QuadraticAlgebra ℤ 1 1) : ZMod 5 := ↑(z.re + 3 * z.im)
  have res_mul (a b : QuadraticAlgebra ℤ 1 1) : res (a * b) = res a * res b := by
    simp only [res, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination (-(a.im : ZMod 5) * (b.im : ZMod 5)) * h5
  have res_zero (z : QuadraticAlgebra ℤ 1 1) : res z = 0 ↔ p ∣ z := by
    change ((↑(z.re + 3 * z.im) : ZMod 5) = 0) ↔ p ∣ z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (5 : ℤ) ∣ z.re + 3 * z.im ↔ p ∣ z
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨3 * t - 2 * z.im, z.im - t⟩, ?_⟩
      ext <;> simp [p] <;> omega
    · rintro ⟨w, rfl⟩
      refine ⟨w.re + 2 * w.im, ?_⟩
      simp [p, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      ring
  have hnorm : QuadraticAlgebra.norm p = 5 := by
    norm_num [p, QuadraticAlgebra.norm_def]
  refine ⟨?_, ?_, hnorm, ?_⟩
  · rw [pow_two]
    ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg QuadraticAlgebra.re h
      norm_num [p] at h0
    · intro h
      have hu := h.map (QuadraticAlgebra.norm : QuadraticAlgebra ℤ 1 1 →* ℤ)
      rw [hnorm, Int.isUnit_iff] at hu
      norm_num at hu
    · intro a b hab
      have hz := (res_zero (a * b)).mpr hab
      rw [res_mul, mul_eq_zero] at hz
      exact hz.imp (res_zero a).mp (res_zero b).mp
  · norm_num
