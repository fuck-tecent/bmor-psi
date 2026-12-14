import Mathlib

theorem Conjectures.Goldbach.AntParamQuadalgSplitTwoFamily : (by
  classical
  exact ∀ (k : ℤ) (z w : QuadraticAlgebra ℤ (2 * k) 1),
    (QuadraticAlgebra.norm z % 2 ≠ 0 ↔ (z.re % 2 ≠ 0 ∧ z.im % 2 = 0)) ∧
    (QuadraticAlgebra.norm z % 2 ≠ 0 → QuadraticAlgebra.norm w % 2 ≠ 0 →
      (z + w).re % 2 = 0 ∧ (z + w).im % 2 = 0)) := by
  intro k z w
  rcases z with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  have hnz : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k) 1) =
      x ^ 2 + x * y - 2 * k * y ^ 2 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  have hnw : QuadraticAlgebra.norm (⟨u, v⟩ : QuadraticAlgebra ℤ (2 * k) 1) =
      u ^ 2 + u * v - 2 * k * v ^ 2 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  change (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k) 1) % 2 ≠ 0 ↔
      (x % 2 ≠ 0 ∧ y % 2 = 0)) ∧
    (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k) 1) % 2 ≠ 0 →
      QuadraticAlgebra.norm (⟨u, v⟩ : QuadraticAlgebra ℤ (2 * k) 1) % 2 ≠ 0 →
      (x + u) % 2 = 0 ∧ (y + v) % 2 = 0)
  rw [hnz, hnw]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hziff : (x ^ 2 + x * y - 2 * k * y ^ 2) % 2 ≠ 0 ↔ (x % 2 ≠ 0 ∧ y % 2 = 0) := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy, sq, Int.add_emod, Int.mul_emod, Int.sub_emod] <;> norm_num
  have hwiff : (u ^ 2 + u * v - 2 * k * v ^ 2) % 2 ≠ 0 ↔ (u % 2 ≠ 0 ∧ v % 2 = 0) := by
    rcases hu with hu | hu <;> rcases hv with hv | hv <;>
      simp [hu, hv, sq, Int.add_emod, Int.mul_emod, Int.sub_emod] <;> norm_num
  refine ⟨hziff, ?_⟩
  intro hz hw
  have hx' : x % 2 ≠ 0 := (hziff.mp hz).1
  have hy' : y % 2 = 0 := (hziff.mp hz).2
  have hu' : u % 2 ≠ 0 := (hwiff.mp hw).1
  have hv' : v % 2 = 0 := (hwiff.mp hw).2
  omega
