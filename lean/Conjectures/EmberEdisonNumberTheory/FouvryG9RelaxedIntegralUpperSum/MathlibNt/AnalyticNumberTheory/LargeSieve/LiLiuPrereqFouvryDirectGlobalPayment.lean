import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectGlobalParameters

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectGlobalPayment (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem c2_direct_common_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η < ε ∧ 416*η ≤ ε/4 := by
  obtain ⟨η, hη, hηε, hpay⟩ := c2_direct_loss_allowance hε (by norm_num : (0 : ℝ) ≤ 416)
  refine ⟨min η 1, lt_min hη (by norm_num), min_le_right _ _,
    lt_of_le_of_lt (min_le_left _ _) hηε, ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left η 1) (by norm_num : (0 : ℝ) ≤ 416)).trans hpay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
