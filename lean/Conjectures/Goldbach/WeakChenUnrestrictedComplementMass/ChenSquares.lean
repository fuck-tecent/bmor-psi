import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenSquaresCount
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin. -/
namespace ChenMass

open Filter

/-- Large squares and the exceptional complement 1 fit the allocated error. -/
theorem square_bound :
    ∀ᶠ N : ℕ in atTop, ((squareCost N).card:ℝ) ≤ 1/10000 * WangSieve.H N := by
  filter_upwards [square_small] with N hN
  refine hN.trans ?_
  rw [WangSieve.H, ← mul_div_assoc, ← mul_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith only [WangSieve.sing_half N]) (by positivity)

end ChenMass
