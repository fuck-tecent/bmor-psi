import Mathlib

theorem Conjectures.Goldbach.AntoImagInertTwoFfourCosetAndNonufdThirtyfive : (by
  classical
  exact
    let R35 := QuadraticAlgebra ℤ (-9) 1
    let nm35 : R35 → ℤ := fun z => z.re ^ 2 + z.re * z.im + 9 * z.im ^ 2
    (∀ z : R35, nm35 z ≠ 2 ∧ nm35 z ≠ 3) ∧
    ((⟨0, 1⟩ : R35) * ⟨1, -1⟩ = ⟨3, 0⟩ * ⟨3, 0⟩ ∧ Irreducible (⟨0, 1⟩ : R35)) ∧
    (∀ z : R35, ¬ (Even z.re ∧ Even z.im) ↔ Odd (nm35 z)) ∧
    (∀ u v : ℤ, ∃ a₁ b₁ a₂ b₂ : ℤ,
      ¬ (Even a₁ ∧ Even b₁) ∧ ¬ (Even a₂ ∧ Even b₂) ∧ a₁ + a₂ = u ∧ b₁ + b₂ = v)) := by
  let R := QuadraticAlgebra ℤ (-9) 1
  let N : R → ℤ := fun z => z.re ^ 2 + z.re * z.im + 9 * z.im ^ 2
  have eq (z : R) : QuadraticAlgebra.norm z = N z := by
    rw [QuadraticAlgebra.norm_def]
    dsimp [N]
    ring
  have bounds (z : R) : N z = 0 ∨ N z = 1 ∨ 4 ≤ N z := by
    dsimp [N]
    by_cases h : z.im = 0
    · simp only [h, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      by_cases e : z.re = 0 ∨ z.re = 1 ∨ z.re = -1
      · rcases e with e|e|e <;> norm_num [e]
      · have t : z.re ≤ -2 ∨ 2 ≤ z.re := by omega
        right; right
        rcases t with t|t <;> nlinarith
    · have t : 1 ≤ z.im ^ 2 := by
        rcases (show z.im ≤ -1 ∨ 1 ≤ z.im by omega) with t|t <;> nlinarith
      right; right
      nlinarith [sq_nonneg (2*z.re + z.im)]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z
    change N z ≠ 2 ∧ N z ≠ 3
    have := bounds z
    omega
  · ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  · have hw : QuadraticAlgebra.norm (⟨0,1⟩ : R) = 9 := by rw [eq]; norm_num [N]
    constructor
    · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hw, Int.isUnit_iff]
      norm_num
    · intro x y h
      rw [h, map_mul, eq, eq] at hw
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit, eq, eq]
      rcases bounds x with hx|hx|hx
      · simp [hx] at hw
      · exact Or.inl (hx.symm ▸ isUnit_one)
      rcases bounds y with hy|hy|hy
      · simp [hy] at hw
      · exact Or.inr (hy.symm ▸ isUnit_one)
      · nlinarith
  · intro z
    simp only [← Int.not_even_iff_odd, Int.even_add, Int.even_mul, pow_two]
    have h : ¬ Even (9 : ℤ) := by norm_num
    tauto
  · intro u v
    by_cases h : Even u
    · refine ⟨1, 0, u-1, v, ?_, ?_, by ring, by ring⟩ <;> simp [h]
    · refine ⟨0, 1, u, v-1, ?_, ?_, by ring, by ring⟩ <;> simp [h]
