import Mathlib

private lemma tp_aux (t1 y1 t2 y2 : ℤ) (h1 : 0 < t1) (h1' : 5 * y1 ^ 2 < t1 ^ 2)
    (h2 : 0 < t2) (h2' : 5 * y2 ^ 2 < t2 ^ 2) : 5 * (y1 * y2) < t1 * t2 := by
  by_contra h
  rw [not_lt] at h
  have h3 : 0 < t1 * t2 := mul_pos h1 h2
  have h4 : (t1 * t2) ^ 2 ≤ (5 * (y1 * y2)) ^ 2 := by nlinarith
  have h5 : 25 * (y1 ^ 2 * y2 ^ 2) < t1 ^ 2 * t2 ^ 2 := by
    nlinarith [sq_nonneg y1, sq_nonneg y2, mul_pos (pow_pos h1 2) (pow_pos h2 2)]
  nlinarith

theorem Conjectures.Goldbach.AntQgold5TotallyPositiveClosure : (by
  classical
  exact ∀ z w : QuadraticAlgebra ℤ 1 1,
    (0 < 2 * z.re + z.im ∧ 0 < QuadraticAlgebra.norm z) →
    (0 < 2 * w.re + w.im ∧ 0 < QuadraticAlgebra.norm w) →
    (0 < 2 * (z + w).re + (z + w).im ∧ 0 < QuadraticAlgebra.norm (z + w)) ∧
    (0 < 2 * (z * w).re + (z * w).im ∧ 0 < QuadraticAlgebra.norm (z * w))) := by
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  have hm : 0 < QuadraticAlgebra.norm ((⟨x, y⟩ : QuadraticAlgebra ℤ 1 1) * ⟨u, v⟩) := by
    rw [map_mul]; exact mul_pos h2 h4
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at *
  have a1 : 5 * y ^ 2 < (2 * x + y) ^ 2 := by nlinarith
  have a2 : 5 * v ^ 2 < (2 * u + v) ^ 2 := by nlinarith
  have k1 := tp_aux _ _ _ _ h1 a1 h3 a2
  have k2 := tp_aux (2 * x + y) (-y) (2 * u + v) v h1 (by nlinarith) h3 a2
  refine ⟨⟨by linarith, by nlinarith⟩, ⟨by nlinarith, hm⟩⟩
