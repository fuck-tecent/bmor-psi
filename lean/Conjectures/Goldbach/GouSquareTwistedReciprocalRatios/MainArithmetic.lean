import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.StripInterpolation

namespace SquareStrip

open Complex.HadamardThreeLines

theorem square_saving_range {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    0 < η / (5 - η) ∧ η / (5 - η) ≤ 1 / 2 := by
  have hd : 0 < 5 - η := by linarith
  exact ⟨div_pos hη hd, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem uniform_power_saving {η ε B Cleft Cright : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (hε : 0 < ε) (hB : 0 ≤ B)
    (hCl : 0 < Cleft) (hCr : 0 < Cright) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
      ∀ E : ℂ → ℂ, DiffContOnCl ℂ E (verticalStrip (η / 2) (5 / 2)) →
      (∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ z : ℂ, η / 2 ≤ z.re → z.re ≤ 5 / 2 →
        ‖E z‖ ≤ M * (1 + |z.im|) ^ D) →
      (∀ z : ℂ, z.re = η / 2 → ‖E z‖ ≤ Cleft * U ^ (1 + ε) * (1 + |z.im|) ^ B) →
      (∀ z : ℂ, z.re = 5 / 2 → ‖E z‖ ≤ Cright * ((k : ℝ) * l) ^ (2 : ℕ)) →
      ‖E (η : ℂ)‖ ≤ C * U ^ (1 - η / (5 - η) + ε) * ((k : ℝ) * l) ^ (2 : ℝ) := by
  let t := η / (5 - η)
  let loss := stripLoss (η / 2) (5 / 2) B
  have ht₀ : 0 < t := (square_saving_range hη hη').1
  have ht₁ : t ≤ 1 := (square_saving_range hη hη').2.trans (by norm_num)
  have hloss : 0 < loss := stripLoss_pos _ _ _
  let C := loss * Cleft ^ (1 - t) * Cright ^ t
  have hC : 0 < C := mul_pos (mul_pos hloss (Real.rpow_pos_of_pos hCl _))
    (Real.rpow_pos_of_pos hCr _)
  refine ⟨C, hC, ?_⟩
  intro U hU k l hk hl E hE hg hleft hright
  let K : ℝ := (k : ℝ) * l
  have hU₁ : 1 ≤ U := by linarith
  have hU₀ : 0 ≤ U := by linarith
  have hK₁ : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hl)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK₁
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK₁
  have hR : ∀ z : ℂ, z.re = 5 / 2 → ‖E z‖ ≤ (Cright * K ^ 2) * (1 + |z.im|) ^ B := by
    intro z hz
    have hw : 1 ≤ (1 + |z.im|) ^ B := Real.one_le_rpow (by linarith [abs_nonneg z.im]) hB
    exact (hright z hz).trans (le_mul_of_one_le_right (mul_nonneg hCr.le (sq_nonneg K)) hw)
  have hstrip : η / 2 < (5 : ℝ) / 2 := by linarith
  have hηstrip : η / 2 ≤ η ∧ η ≤ (5 : ℝ) / 2 := ⟨by linarith, by linarith⟩
  have h :=
    polynomial_three_lines hstrip hηstrip hB (mul_nonneg hCl.le (Real.rpow_nonneg hU₀ _))
      (mul_nonneg hCr.le (sq_nonneg K)) hE hg hleft hR
  have ht : (η - η / 2) / (5 / 2 - η / 2) = t := by
    dsimp [t]
    have hden : (5 : ℝ) - η ≠ 0 := by linarith
    field_simp
    ring
  rw [ht] at h
  have hexp : (1 + ε) * (1 - t) ≤ 1 - t + ε := by nlinarith [mul_nonneg hε.le ht₀.le]
  have hu : (U ^ (1 + ε)) ^ (1 - t) ≤ U ^ (1 - t + ε) := by
    rw [← Real.rpow_mul hU₀]
    exact Real.rpow_le_rpow_of_exponent_le hU₁ hexp
  have hkpow : (K ^ 2) ^ t ≤ K ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact Real.rpow_le_self_of_one_le hK₂ ht₁
  calc
    ‖E (η : ℂ)‖ ≤ loss * (Cleft * U ^ (1 + ε)) ^ (1 - t) * (Cright * K ^ 2) ^ t := h
    _ = C * (U ^ (1 + ε)) ^ (1 - t) * (K ^ 2) ^ t := by
      dsimp only [C]
      rw [Real.mul_rpow hCl.le (Real.rpow_nonneg hU₀ _), Real.mul_rpow hCr.le (sq_nonneg K)]
      ring
    _ ≤ C * U ^ (1 - t + ε) * K ^ (2 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu hC.le) hkpow
        (Real.rpow_nonneg (sq_nonneg K) _) (mul_nonneg hC.le (Real.rpow_nonneg hU₀ _))

end SquareStrip
