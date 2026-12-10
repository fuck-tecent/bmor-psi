import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs

open KcShiftTII KcShiftSharp

namespace KcShiftTuple

/-- Section 16.4(v). The margin below the required exponent absorbs log-log losses. -/
theorem tupleParameters {r k : ℕ} (hr : 1 ≤ r) (hk : 2 * r + 5 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hgap : γ < ((k : ℝ) - 4) / 4 - (r : ℝ) / 2) :
    ∃ θ ζ ι ϱ C E : ℝ, ParamHypS θ ζ ι ϱ (1 / 11) C E ζ k ∧
      2 - C - E / 2 < -(r : ℝ) / 2 - γ := by
  let g := ((k : ℝ) - 4) / 4 - (r : ℝ) / 2 - γ
  let C := min (1 / 100 : ℝ) (g / 16)
  let z := g / (k : ℝ)
  have hk' : 1 ≤ k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg : 0 < g := sub_pos.mpr hgap
  have hz : 0 < z := div_pos hg hkr
  have hzk : z * (k : ℝ) = g := div_mul_cancel₀ _ hkr.ne'
  have hzlt : z < 1 / 4 := (div_lt_iff₀ hkr).mpr (by dsimp [g]; linarith)
  have hC : 0 < C := lt_min (by norm_num) (by positivity)
  have hC1 : C ≤ 1 / 100 := min_le_left _ _
  have hCg : C ≤ g / 16 := min_le_right _ _
  have hgk : 4 * g = (k : ℝ) - 4 - 2 * r - 4 * γ := by dsimp [g]; ring
  refine ⟨z / 4, 1 - C, 1 - z, 1 - z / 2, C, r + 4 + 2 * γ + g / 2, ?_, ?_⟩
  · unfold ParamHypS Fpar
    rw [sub_mul, one_mul, hzk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, hC, ?_,
      Or.inr rfl, ?_, hk', ?_, ?_⟩ <;>
      linarith only [hz, hzlt, hg, hrr, hC, hC1, hCg, hgk, hγ]
  · linarith only [hg, hC]

end KcShiftTuple
