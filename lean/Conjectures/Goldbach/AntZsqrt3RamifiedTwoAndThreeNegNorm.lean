import Mathlib

namespace z3rAux

theorem dvd_iff1 (z : Zsqrtd 3) : (⟨1, 1⟩ : Zsqrtd 3) ∣ z ↔ 2 ∣ z.re + z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.re + 2 * w.im, ?_⟩
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨2 * z.im - k, k - z.im⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [Zsqrtd.re_mul]
      linarith
    · simp [Zsqrtd.im_mul]
      ring

theorem dvd_iff2 (z : Zsqrtd 3) : (⟨0, 1⟩ : Zsqrtd 3) ∣ z ↔ 3 ∣ z.re := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.im, ?_⟩
    simp [Zsqrtd.re_mul]
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im, k⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [Zsqrtd.re_mul]
      linarith
    · simp [Zsqrtd.im_mul]

theorem norm1 : (⟨1, 1⟩ : Zsqrtd 3).norm = -2 := by
  simp [Zsqrtd.norm_def]

theorem norm2 : (⟨0, 1⟩ : Zsqrtd 3).norm = -3 := by
  simp [Zsqrtd.norm_def]

theorem prime1 : Prime (⟨1, 1⟩ : Zsqrtd 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg Zsqrtd.re h
    simp at this
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, norm1, Int.isUnit_iff]
    omega
  · intro a b h
    rw [dvd_iff1] at h
    rw [dvd_iff1, dvd_iff1]
    have h' : (2 : ℤ) ∣ (a.re + a.im) * (b.re + b.im) := by
      have e : (a.re + a.im) * (b.re + b.im)
          = ((a * b).re + (a * b).im) - 2 * (a.im * b.im) := by
        simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      rw [e]
      exact dvd_sub h (dvd_mul_right _ _)
    exact Int.prime_two.dvd_or_dvd h'

theorem prime2 : Prime (⟨0, 1⟩ : Zsqrtd 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg Zsqrtd.im h
    simp at this
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, norm2, Int.isUnit_iff]
    omega
  · intro a b h
    rw [dvd_iff2] at h
    rw [dvd_iff2, dvd_iff2]
    have h' : (3 : ℤ) ∣ a.re * b.re := by
      have e : a.re * b.re = (a * b).re - 3 * (a.im * b.im) := by
        simp [Zsqrtd.re_mul]
        ring
      rw [e]
      exact dvd_sub h (dvd_mul_right _ _)
    exact Int.prime_three.dvd_or_dvd h'

theorem key2 : ∀ u v : ZMod 3, u * u - 3 * v * v ≠ 2 := by decide

theorem key3 : ∀ u v : ZMod 9, u * u - 3 * v * v ≠ 3 := by decide

theorem no_norm (z : Zsqrtd 3) : z.norm ≠ 2 ∧ z.norm ≠ 3 := by
  rw [Zsqrtd.norm_def]
  constructor
  · intro h
    have h' := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h'
    exact key2 _ _ h'
  · intro h
    have h' := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at h'
    exact key3 _ _ h'

end z3rAux

open z3rAux in
theorem Conjectures.Goldbach.AntZsqrt3RamifiedTwoAndThreeNegNorm : (by
  classical
  exact Prime (⟨1, 1⟩ : Zsqrtd 3) ∧
    (⟨1, 1⟩ : Zsqrtd 3).norm = -2 ∧
    Prime (⟨0, 1⟩ : Zsqrtd 3) ∧
    (⟨0, 1⟩ : Zsqrtd 3).norm = -3 ∧
    (∀ z : Zsqrtd 3, z.norm ≠ 2 ∧ z.norm ≠ 3)) := by
  exact ⟨prime1, norm1, prime2, norm2, no_norm⟩
