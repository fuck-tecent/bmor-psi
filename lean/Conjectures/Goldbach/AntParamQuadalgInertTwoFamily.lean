import Mathlib

theorem Conjectures.Goldbach.AntParamQuadalgInertTwoFamily : (by
  classical
  exact ∀ (k : ℤ) (z : QuadraticAlgebra ℤ (2 * k + 1) 1),
    (QuadraticAlgebra.norm z % 2 = 0 ↔ (z.re % 2 = 0 ∧ z.im % 2 = 0)) ∧
    (QuadraticAlgebra.norm z).natAbs ≠ 2) := by
  intro k z
  rcases z with ⟨x, y⟩
  have hn : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k + 1) 1) =
      x ^ 2 + x * y - (2 * k + 1) * y ^ 2 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  change (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k + 1) 1) % 2 = 0 ↔
      (x % 2 = 0 ∧ y % 2 = 0)) ∧
    (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (2 * k + 1) 1)).natAbs ≠ 2
  rw [hn]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hiff : (x ^ 2 + x * y - (2 * k + 1) * y ^ 2) % 2 = 0 ↔ (x % 2 = 0 ∧ y % 2 = 0) := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy, sq, Int.add_emod, Int.mul_emod, Int.sub_emod] <;> norm_num
  refine ⟨hiff, ?_⟩
  intro h2
  by_cases he : x % 2 = 0 ∧ y % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
    have h4 : (2 * a) ^ 2 + (2 * a) * (2 * b) - (2 * k + 1) * (2 * b) ^ 2 =
        4 * (a ^ 2 + a * b - (2 * k + 1) * b ^ 2) := by ring
    have h4' : (4 * (a ^ 2 + a * b - (2 * k + 1) * b ^ 2)).natAbs =
        4 * (a ^ 2 + a * b - (2 * k + 1) * b ^ 2).natAbs := by
      rw [Int.natAbs_mul]
      norm_num
    rw [h4, h4'] at h2
    omega
  · have hodd : (x ^ 2 + x * y - (2 * k + 1) * y ^ 2) % 2 ≠ 0 := fun h0 => he (hiff.mp h0)
    rcases lt_trichotomy (x ^ 2 + x * y - (2 * k + 1) * y ^ 2) 0 with hlt | hzero | hgt
    · have hneg : (x ^ 2 + x * y - (2 * k + 1) * y ^ 2).natAbs =
          -(x ^ 2 + x * y - (2 * k + 1) * y ^ 2) := by
        rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    · exact absurd (by omega : (x ^ 2 + x * y - (2 * k + 1) * y ^ 2) % 2 = 0) hodd
    · have hpos : (x ^ 2 + x * y - (2 * k + 1) * y ^ 2).natAbs =
          x ^ 2 + x * y - (2 * k + 1) * y ^ 2 := Int.natAbs_of_nonneg (by omega)
      omega
