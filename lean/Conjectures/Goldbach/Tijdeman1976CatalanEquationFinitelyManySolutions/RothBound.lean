import Mathlib
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.RothTheorem

namespace TijdemanApproximation

theorem cubic_denominator_bound {α M : ℝ} (halg : IsAlgebraic ℚ α) :
    ∃ N : ℕ, ∀ a b : ℕ, 1 ≤ b → (a : ℝ)/b < α →
      (b : ℝ)^3 * |α - (a : ℝ)/b| ≤ M → b ≤ N := by
  by_cases hirr : Irrational α
  · obtain ⟨C,hC,hR⟩ :=
      TijdemanRoth1955.approximation
        α hirr halg (1/2) (by norm_num)
    obtain ⟨N,hN⟩ := exists_nat_ge ((M / C)^2)
    refine ⟨N, fun a b hb _ h => ?_⟩
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hr := hR (a : ℤ) b hb
    rw [Int.cast_natCast] at hr
    have hden : 0 < (b : ℝ) ^ ((2 : ℝ)+1/2) := Real.rpow_pos_of_pos hb' _
    have hlow := (div_le_iff₀ hden).mp hr
    have hs := mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg (b : ℝ))
    have hid : (b : ℝ)^((2:ℝ)+1/2) * Real.sqrt b = (b : ℝ)^3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb']
      norm_num
    rw [mul_assoc, hid, mul_comm |α - (a : ℝ)/b|] at hs
    have hsmall : Real.sqrt b ≤ M / C := (le_div_iff₀ hC).mpr (by linarith)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsmall 2
    rw [Real.sq_sqrt hb'.le] at hsq
    exact_mod_cast hsq.trans hN
  · obtain ⟨r, rfl⟩ := not_not.mp hirr
    obtain ⟨N,hN⟩ := exists_nat_ge (M * (r.den : ℝ))
    refine ⟨N, fun a b hb hlt h => ?_⟩
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hp : (0 : ℤ) < r.num * b - (a : ℤ) * r.den := by
      rw [Rat.cast_def] at hlt
      exact_mod_cast sub_pos.mpr ((div_lt_div_iff₀ hb' hd).mp hlt)
    have hdist : 1 ≤ ((r : ℝ) - (a : ℝ)/b) * b * r.den := by
      rw [Rat.cast_def]
      have hid : ((r.num : ℝ) / r.den - (a : ℝ)/b) * b * r.den =
          (r.num : ℝ)*b - (a : ℝ)*r.den := by field_simp
      rw [hid]; exact_mod_cast (show (1 : ℤ) ≤ r.num*b - (a : ℤ)*r.den by omega)
    rw [abs_of_pos (sub_pos.mpr hlt)] at h
    have h₂ := mul_le_mul_of_nonneg_right hdist (sq_nonneg (b : ℝ))
    have h₃ := mul_le_mul_of_nonneg_right h hd.le
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h₄ := mul_le_mul_of_nonneg_left hb1 hb'.le
    have hle : (b : ℝ) ≤ M*r.den := by linarith only [h₂,h₃,h₄]
    exact_mod_cast hle.trans hN

end TijdemanApproximation
