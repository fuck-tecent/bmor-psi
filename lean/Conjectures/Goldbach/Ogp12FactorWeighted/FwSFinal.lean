import Conjectures.Goldbach.Ogp12FiWeighted.Asymptotic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Filter
noncomputable section

/- Keep the logarithmic factor W as a separate real variable to avoid
   expanding its 256th power in polynomial normalisation. -/
set_option maxRecDepth 4096 in
lemma fw_final_numeric {X G W H : ℝ} (hx : 0 ≤ X) (hg : 1 ≤ G)
    (hw : 1 ≤ W) (hh : 0 < H) (hd : 6000*W*H ≤ G) :
    5000*X*W/G + (G^300*(X/G^1000) + 2*(144*X*W/G^8)) +
      (G^300*(X/G^1000) + 2*(144*X*W/G^8)) ≤ X/H := by
  have hp : 0 < G := by positivity
  have h1 : G^300*(X/G^1000) ≤ X*W/G := by
    refine le_trans (b:=X/G) ?_ (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hx hw) hp.le)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp,
      mul_comm (G^300) X,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by decide)) hx
  have h2 : 144*X*W/G^8 ≤ 144*X*W/G :=
    div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hg (by decide))
  calc
    _ ≤ 5000*X*W/G + (X*W/G + 2*(144*X*W/G)) + (X*W/G + 2*(144*X*W/G)) := by gcongr
    _ = 5578*X*W/G := by ring
    _ ≤ 6000*X*W/G := by gcongr; norm_num
    _ ≤ _ := by
      rw [div_le_div_iff₀ hp hh, mul_comm (6000:ℝ) X, mul_assoc X 6000 W, mul_assoc X (6000*W) H]
      exact mul_le_mul_of_nonneg_left hd hx

set_option maxRecDepth 4096 in
lemma fw_final (j : ℕ) : ∀ᶠ X : ℝ in atTop,
    let G := Real.log X ^ (j+300)
    let L := G ^ 1000
    (G^24)^8 ≤ X ∧
      (5000*X*(1+Real.log X)^256/G +
        (G^300*(X/L) + 2*(144*X*(1+Real.log X)^256/G^8)) +
        (G^300*(X/L) + 2*(144*X*(1+Real.log X)^256/G^8)) ≤ X / Real.log X ^ j) := by
  filter_upwards [eventually_gt_atTop 0, log_large 1,
    log_dominate 1 6000 (by decide : (256:ℕ)<300),
    logarithmic_power (δ:=1) zero_lt_one 1 ((j+300)*24*8)] with X hx hl hd hh
  dsimp only
  constructor
  · rw [one_mul,Real.rpow_one,pow_mul,pow_mul] at hh
    exact hh
  · refine fw_final_numeric hx.le (one_le_pow₀ hl) (one_le_pow₀ ?_) (by positivity) ?_
    · linarith
    · rw [pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
