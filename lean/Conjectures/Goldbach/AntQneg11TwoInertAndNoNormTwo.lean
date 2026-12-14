import Mathlib

namespace q11tAux

theorem no_norm_two (z : QuadraticAlgebra ℤ (-3) 1) : QuadraticAlgebra.norm z ≠ 2 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hy : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  rw [hy] at h
  have h1 : z.re ≤ 1 := by nlinarith
  have h2 : -1 ≤ z.re := by nlinarith
  interval_cases (z.re) <;> omega

theorem two_dvd_iff (z : QuadraticAlgebra ℤ (-3) 1) :
    (⟨2, 0⟩ : QuadraticAlgebra ℤ (-3) 1) ∣ z ↔
      ((z.re : ZMod 2) = 0 ∧ (z.im : ZMod 2) = 0) := by
  rw [QuadraticAlgebra.mk_zero_eq_C, QuadraticAlgebra.C_eq_algebraMap,
    QuadraticAlgebra.algebraMap_dvd_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem key2 : ∀ x y u v : ZMod 2,
    x * u + (-3) * y * v = 0 → x * v + y * u + 1 * y * v = 0 →
      (x = 0 ∧ y = 0) ∨ (u = 0 ∧ v = 0) := by
  decide

theorem prime_two : Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg QuadraticAlgebra.re h
    simp at this
  · intro h
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff,
      QuadraticAlgebra.norm_def] at h
    norm_num at h
  · intro a b h
    rw [two_dvd_iff] at h
    rw [two_dvd_iff, two_dvd_iff]
    obtain ⟨h1, h2⟩ := h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at h1 h2
    push_cast at h1 h2
    exact key2 _ _ _ _ h1 h2

end q11tAux

open q11tAux in
theorem Conjectures.Goldbach.AntQneg11TwoInertAndNoNormTwo : (by
  classical
  exact (∀ z : QuadraticAlgebra ℤ (-3) 1, QuadraticAlgebra.norm z ≠ 2) ∧
    Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ (-3) 1)) := by
  exact ⟨no_norm_two, prime_two⟩
