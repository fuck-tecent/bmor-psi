import Mathlib

namespace KcShiftCor82Parameters

theorem exists_parameters (D γ : ℝ) (hD : 0 ≤ D) (hγ : 0 < γ) (k : ℕ)
    (hk : (k : ℝ) > 7 + 4 * (D + γ)) :
    ∃ θ₂ ζ ι ϱ C E : ℝ, 0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧
      0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧ 0 < C ∧ 0 < E ∧
      0 < E + 4 * C - 2 * ζ ∧ 1 ≤ k ∧
      ι * (k : ℝ) > 2 * (E + 4 * C - 2 * ζ) + ϱ ∧
      5 < E ∧ 5 / 2 - C - E / 2 < -D - γ := by
  let g := ((k : ℝ) - 7) / 4 - (D + γ)
  have hg : 0 < g := by
    dsimp only [g]
    linarith only [hk]
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : 1 ≤ k := by
    have h : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk, hD, hγ]
    exact_mod_cast h
  let c : ℝ := min (1 / 100) (g / (16 * ((k : ℝ) + 1)))
  have hd : 0 < 16 * ((k : ℝ) + 1) := by positivity
  have hc : 0 < c := lt_min (by norm_num) (div_pos hg hd)
  have hc' : c ≤ 1 / 100 := min_le_left _ _
  have hsmall : c * (16 * ((k : ℝ) + 1)) ≤ g :=
    (le_div_iff₀ hd).mp (min_le_right _ _)
  have hgap : 0 < 2 * g - (4 * (k : ℝ) + 10) * c := by
    nlinarith only [hsmall, hg, hc, mul_nonneg hk0 hc.le]
  have hid : 4 * g = (k : ℝ) - 7 - 4 * (D + γ) := by
    dsimp only [g]
    ring
  have hsep : (1 - 4 * c) * (k : ℝ) >
      2 * ((5 + 2 * (D + γ) + g) + 4 * c - 2 * (1 - c)) + (1 - 2 * c) := by
    nlinarith only [hid, hgap]
  refine ⟨c, 1 - c, 1 - 4 * c, 1 - 2 * c, c, 5 + 2 * (D + γ) + g,
    hc, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_, ?_, hk1, hsep, ?_, ?_⟩
  all_goals linarith only [hc, hc', hg, hD, hγ]

end KcShiftCor82Parameters
