import Conjectures.Goldbach.Ogp12FactorWeighted.FwEnv

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section


set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma fw_env (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {j : ℕ} (hj : 300 ≤ j) : ∀ᶠ X : ℝ in atTop,
    FwEnv X α δ (Real.log X ^ j) (X ^ δ) ((Real.log X ^ j) ^ 1000) := by
  obtain ⟨C, hc, hspec⟩ := PDisp.spec_exists
  have hj' : 64 < j * 1000 := by omega
  filter_upwards [eventually_gt_atTop 1, log_large 1000000, small_divisors hδ,
    logarithmic_power hδ 1 (j * 1000 * 1000), log_dominate 1 1 (by omega : 16 < j * 1000),
    log_dominate (1 + Real.log 10) 540 hj', fw_band_uniform α (j * 1000),
    fw_wide_div hδ, log_large C, fwSelect_loss hδ (j*8) 12500] with X hx hl hs he hq hp hb hw hC hsel
  have hl' : 1 ≤ Real.log X := by linarith only [hl]
  have hx' : 0 < X := by linarith only [hx]
  have hj₁ : Real.log X ≤ Real.log X ^ j := le_self_pow₀ hl' (by omega)
  have hj₂ : Real.log X ^ j ≤ (Real.log X ^ j) ^ 1000 := le_self_pow₀ (one_le_pow₀ hl') (by decide)
  rw [one_mul, pow_mul, pow_mul] at he
  rw [one_mul, pow_mul] at hq
  rw [pow_mul] at hp hb
  have hlog : 1 + Real.log X ≤ Real.log X ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ hl' (by omega : 2 ≤ j))
    nlinarith only [hl]
  have hsel' : ((Real.log X ^ j)^8)^3 * (((Real.log X ^ j)^1000)^100)^
      (4*Real.log ((Real.log X ^ j)^8) / Real.log 2) ≤ X^δ := by
    dsimp only at hsel
    rw [pow_mul] at hsel
    rw [← pow_mul (Real.log X ^ j) 1000 100, show 1000 * 100 = 8 * (12500 : ℕ) by decide, pow_mul]
    exact hsel
  refine ⟨hx.le, hl', by linarith only [hlog,hl], hl.trans hj₁, hlog, pow_le_pow_right₀ (one_le_pow₀ hl') (by decide),
    pow_le_pow_right₀ (one_le_pow₀ hl') (by decide), rfl, hl.trans (hj₁.trans hj₂), he, rfl,
    hsel', hw, ⟨C,hc,hC.trans hj₁,hspec⟩, hs, ?_, ?_, ?_, hb⟩
  · intro u hu hu'
    have hi : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx.le
    have h : tau u ^ 4 / u ≤ (1 + Real.log ⌊X⌋₊) ^ 16 :=
      le_trans (single_le_sum (f := fun n => tau n ^ 4 / n) (fun n _ => by positivity)
        (mem_Icc.mpr ⟨hu, Nat.le_floor hu'⟩)) (harmonic_majorant hi 4)
    apply (div_le_iff₀ (by positivity : 0 < (u : ℝ))).mp
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (⌊X⌋₊ : ℝ))
    exact h.trans ((pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log
      (by positivity) (Nat.floor_le hx'.le)) 1) 16).trans hq)
  · have he' : 66 * Real.log X ≤ Real.log X ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by linarith only [hl])
    exact he'.trans ((pow_le_pow_right₀ hl' (by omega : 2 ≤ j)).trans hj₂)
  · rw [physLoss, Real.log_mul (by norm_num) hx'.ne', ← add_assoc, mul_right_comm 540]
    exact mul_le_mul_of_nonneg_right hp hx'.le


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
