import Mathlib

theorem Conjectures.Goldbach.AlgfImagHeegnerNineteenCounterexampleTwoFive : (by
  classical
  exact ¬ ∃ p q : QuadraticAlgebra ℤ (-5) 1,
    Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
    p + q = (⟨2, 5⟩ : QuadraticAlgebra ℤ (-5) 1)) := by
  intro hex
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, hp, hq, h1, h2, h3, h4, hs⟩ := hex
  have e1 := congrArg QuadraticAlgebra.re hs
  have e2 := congrArg QuadraticAlgebra.im hs
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] at e1 e2
  simp only at h1 h2 h3 h4 e1 e2
  have key : ∀ x y : QuadraticAlgebra ℤ (-5) 1, (x.norm = 5 ∨ x.norm = 7 ∨ x.norm = 17) →
      (y.norm = 5 ∨ y.norm = 7 ∨ y.norm = 17) → ¬ Prime (x * y) := by
    intro x y hx hy hpr
    rcases hpr.2.2 x y dvd_rfl with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hn := congrArg QuadraticAlgebra.norm hc
      rw [map_mul, map_mul] at hn
      rcases hx with h | h | h <;> rcases hy with h' | h' | h' <;> rw [h, h'] at hn <;> omega
    · have hn := congrArg QuadraticAlgebra.norm hc
      rw [map_mul, map_mul] at hn
      rcases hx with h | h | h <;> rcases hy with h' | h' | h' <;> rw [h, h'] at hn <;> omega
  have bad4 : ¬ Prime (⟨1, 4⟩ : QuadraticAlgebra ℤ (-5) 1) := by
    have e : (⟨1, 4⟩ : QuadraticAlgebra ℤ (-5) 1) = ⟨1, -1⟩ * ⟨-4, 1⟩ := by
      rw [QuadraticAlgebra.mk_mul_mk]; norm_num
    rw [e]
    apply key
    · left; rw [QuadraticAlgebra.norm_def]; norm_num
    · right; right; rw [QuadraticAlgebra.norm_def]; norm_num
  have bad3 : ¬ Prime (⟨1, 3⟩ : QuadraticAlgebra ℤ (-5) 1) := by
    have e : (⟨1, 3⟩ : QuadraticAlgebra ℤ (-5) 1) = ⟨2, -1⟩ * ⟨-2, 1⟩ := by
      rw [QuadraticAlgebra.mk_mul_mk]; norm_num
    rw [e]
    apply key
    · right; left; rw [QuadraticAlgebra.norm_def]; norm_num
    · right; left; rw [QuadraticAlgebra.norm_def]; norm_num
  obtain rfl : a = 1 := by omega
  obtain rfl : c = 1 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hb with rfl | rfl | rfl | rfl
  · obtain rfl : d = 4 := by omega
    exact bad4 hq
  · obtain rfl : d = 3 := by omega
    exact bad3 hq
  · exact bad3 hp
  · exact bad4 hp
