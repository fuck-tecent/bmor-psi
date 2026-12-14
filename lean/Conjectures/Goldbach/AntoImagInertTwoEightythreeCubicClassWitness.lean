import Mathlib

theorem Conjectures.Goldbach.AntoImagInertTwoEightythreeCubicClassWitness : (by
  classical
  exact
    let R83 := QuadraticAlgebra ℤ (-21) 1
    let nm83 : R83 → ℤ := fun z => z.re ^ 2 + z.re * z.im + 21 * z.im ^ 2
    (∀ z : R83, nm83 z ≠ 2 ∧ nm83 z ≠ 3 ∧ nm83 z ≠ 7) ∧
    ((⟨2, 1⟩ : R83) * ⟨3, -1⟩ = ⟨27, 0⟩ ∧ Irreducible (⟨2, 1⟩ : R83)) ∧
    (∀ z : R83, ¬ (Even z.re ∧ Even z.im) ↔ Odd (nm83 z))) := by
  let R := QuadraticAlgebra ℤ (-21) 1
  let N : R → ℤ := fun z => z.re ^ 2 + z.re * z.im + 21 * z.im ^ 2
  have hn (z : R) : QuadraticAlgebra.norm z = N z := by
    rw [QuadraticAlgebra.norm_def]
    unfold N
    ring
  have small (z : R) : N z = 0 ∨ N z = 1 ∨ N z = 4 ∨ 9 ≤ N z := by
    unfold N
    by_cases h : z.im = 0
    · rw [h]
      by_cases k : -2 ≤ z.re ∧ z.re ≤ 2
      · obtain ⟨hl, hu⟩ := k
        interval_cases z.re <;> norm_num
      · right; right; right
        rcases le_or_gt 3 z.re with t | t
        · nlinarith
        · have : z.re ≤ -3 := by omega
          nlinarith
    · right; right; right
      have : 1 ≤ z.im ^ 2 := by
        rcases lt_or_gt_of_ne h with t | t <;> nlinarith
      nlinarith [sq_nonneg (2*z.re + z.im)]
  refine ⟨fun z => ?_, ⟨by rfl, ?_⟩, fun z => ?_⟩
  · change N z ≠ 2 ∧ N z ≠ 3 ∧ N z ≠ 7
    have := small z
    omega
  · constructor
    · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hn, Int.isUnit_iff]
      change ¬ ((27 : ℤ) = 1 ∨ 27 = -1)
      decide
    · intro x y h
      have e := congrArg QuadraticAlgebra.norm h
      rw [map_mul, hn, hn, hn] at e
      change (27 : ℤ) = N x * N y at e
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit, hn, hn]
      rcases small x with a|a|a|a
      · rw [a] at e; simp at e
      · left; rw [a]; exact isUnit_one
      · rw [a] at e; omega
      rcases small y with b|b|b|b
      · rw [b, mul_zero] at e; omega
      · right; rw [b]; exact isUnit_one
      · rw [b] at e; omega
      nlinarith
  · rw [← Int.not_even_iff_odd]
    simp only [Int.even_add, pow_two, Int.even_mul, show ¬ Even (21 : ℤ) by decide]
    tauto
