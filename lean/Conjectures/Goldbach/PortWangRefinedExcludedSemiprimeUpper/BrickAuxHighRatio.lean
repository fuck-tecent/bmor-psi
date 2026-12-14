import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh

/- BrickAuxHighRatio -/
section

/-! Limiting cost ratio for the high-band Rosser sieve at `z = 0.19828`.
Adapted from `EXBrick.upper_ratio` in `LowCert.lean`, using `WangSieve.densityRatio_tendsto`
and Euler-constant cancellation from `PortWangSieveS1BaseCountLowerPremise/Density.lean`
(Goldbach-Proofs). -/

open Filter WangSieve
noncomputable section

namespace EXBrick.High

theorem cost_ratio :
    ∀ᶠ L : ℕ in Filter.atTop,
      WangSieve.densityRatio z L * Real.exp (1/10^7) *
        (WangSieve.upperThree + 1/10^7 + 0.052 / WangSieve.densityLimit z) ≤ 6.777 := by
  apply (((densityRatio_tendsto (by norm_num [z]) (by norm_num [z])).mul_const
    (Real.exp (1/10^7))).mul_const
    (upperThree + 1/10^7 + 0.052 / densityLimit z)).eventually_le_const
  have hdpos : 0 < densityLimit z := by
    rw [densityLimit, z]
    positivity
  have hprod : densityLimit z * upperThree = 4 / (3 * 0.19828) := by
    rw [densityLimit, upperThree, z, Real.exp_neg]
    field_simp
    norm_num
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hd : densityLimit z ≤ 11 := by
    rw [densityLimit, z, div_le_iff₀ (by norm_num)]
    linarith only [he]
  have hmain : densityLimit z * (upperThree + 1/10^7 + 0.052 / densityLimit z) ≤ 6.7765 := by
    have hcancel : densityLimit z * (0.052 / densityLimit z) = 0.052 :=
      mul_div_cancel₀ _ hdpos.ne'
    have hsplit : densityLimit z * (upperThree + 1/10^7 + 0.052 / densityLimit z) =
        densityLimit z * upperThree + densityLimit z * (1/10^7) +
          densityLimit z * (0.052 / densityLimit z) := by ring
    rw [hsplit, hprod, hcancel]
    linarith
  have hnonneg : 0 ≤ densityLimit z * (upperThree + 1/10^7 + 0.052 / densityLimit z) := by
    have hu := upperThree_pos
    positivity
  have hexp : Real.exp (1/10^7) ≤ 1 / (1 - 1/10^7) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    densityLimit z * Real.exp (1/10^7) * (upperThree + 1/10^7 + 0.052 / densityLimit z)
      = Real.exp (1/10^7) * (densityLimit z * (upperThree + 1/10^7 + 0.052 / densityLimit z)) := by
          ring
    _ ≤ (1 / (1 - 1/10^7)) * 6.7765 :=
          mul_le_mul hexp hmain hnonneg (by norm_num)
    _ < 6.777 := by norm_num

end EXBrick.High
end

end
